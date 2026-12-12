/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Embedding a linear multi-hypergraph into a regular uniform linear hypergraph

This file proves the embedding lemma, Lemma 4.4 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku
and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023),
537–618 (arXiv:2101.04698). A linear multi-hypergraph $H$ with edges of size at most $r$ and
maximum degree at most $D$ embeds into an $r$-uniform linear hypergraph $H_{\mathrm{unif}}$ whose
edges meet $V(H)$ either in an edge of $H$ or in at most one vertex.

The paper sketches the proof with Steiner systems, which give degrees between $D - c_r$ and $D$.
Here the gadget is exact: for a prime $p > \max(r, D)$, the lines
$\{(i, a + b i) : 0 \le i < r\}$ of $\{0, \dots, r-1\} \times \mathbb{F}_p$ with slopes
$b \in \{0, \dots, d - 1\}$ form an $r$-uniform linear hypergraph in which every point has degree
exactly $d$, for every $d \le p$. Taking $r p$ disjoint copies of $H$ (with every edge padded to
size $r$) and joining the $r p$ clones of each vertex $x$ by such a gadget of degree
$\tau(x) - d(x)$ gives every vertex any prescribed degree $\tau(x) \in [d(x), D]$.

A multi-hypergraph is an indexed family of edges `E : ι → Finset V` over a finite index set
`s : Finset ι`, so that an edge may repeat. The vocabulary for families is defined here under the
prefix `UE`, pending a shared vocabulary file.

## Main definitions

* `UEIsLinearFam E s`: distinct indices of `s` carry edges sharing at most one vertex.
* `UEmdegree E s v`: the number of indices of `s` whose edge contains `v`.
* `UErestrict emb e`: the trace on `V` of an edge `e` of a hypergraph on `W ⊇ V`.
* `UErestrictMulti emb Hu`: the multiset of nonempty traces on `V` of the edges of `Hu`.
* `UELemma44Statement`: the exact-degree form of Lemma 4.4.

## Main results

* `UE.exists_uniform_embedding_of_target`: the embedding with prescribed degrees $\tau(v)$ on
  the original vertices.
* `UE.lemma44Statement_holds`: the exact-degree form, every vertex of $H_{\mathrm{unif}}$ has
  degree exactly $D$.
* `UE.exists_almost_regular_uniform_embedding`: Lemma 4.4 in the paper's form, (4.4.1)–(4.4.3).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

universe u v

section Vocabulary

variable {V : Type u} {ι : Type v}

/-- **Linear indexed family of edges.** The family $(E_i)_{i \in s}$ is linear when
$|E_i \cap E_j| \le 1$ for all distinct $i, j \in s$. Equal edges at distinct indices are allowed
only if they have at most one vertex. -/
def UEIsLinearFam [DecidableEq V] (E : ι → Finset V) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → #(E i ∩ E j) ≤ 1

/-- **Degree in an indexed family of edges.** The degree of $v$ in $(E_i)_{i \in s}$ is the
number of indices $i \in s$ with $v \in E_i$, counted with multiplicity of edges. -/
def UEmdegree [DecidableEq V] (E : ι → Finset V) (s : Finset ι) (v : V) : ℕ :=
  #(s.filter fun i => v ∈ E i)

variable [Fintype V] {W : Type*} [DecidableEq W]

/-- **Trace of an edge on a subset.** For an embedding $V \hookrightarrow W$ and $e \subseteq W$,
the trace of $e$ on $V$ is $\{v \in V : \mathrm{emb}(v) \in e\}$. -/
def UErestrict (emb : V ↪ W) (e : Finset W) : Finset V :=
  univ.filter fun v => emb v ∈ e

/-- **Restriction of a hypergraph to a subset, as a multiset.** For an embedding
$V \hookrightarrow W$ and a hypergraph $H_u$ on $W$, this is the paper's
$H_u|_{V} = \{e \cap V : e \in H_u,\ e \cap V \ne \emptyset\}$, kept as a multiset. -/
def UErestrictMulti (emb : V ↪ W) (Hu : Finset (Finset W)) : Multiset (Finset V) :=
  (Hu.val.map (UErestrict emb)).filter fun e => e.Nonempty

/-- The trace of an edge on $V$ is its preimage under the embedding. -/
theorem UErestrict_eq_preimage (emb : V ↪ W) (e : Finset W) :
    UErestrict emb e = e.preimage emb emb.injective.injOn := by
  ext v
  simp [UErestrict]

end Vocabulary

/-- **Lemma 4.4, exact-degree form.** For all $r \ge 2$ and $D \ge 1$ and every linear
multi-hypergraph $(E_i)_{i \in s}$ on a finite type $V$ with $1 \le |E_i| \le r$ and every degree
at most $D$, there are a finite type $W$, an embedding $V \hookrightarrow W$ and an $r$-uniform
linear hypergraph $H_u$ on $W$ in which every vertex has degree exactly $D$, together with an
injective choice of edges $t_i \in H_u$ ($i \in s$) with trace $E_i$ on $V$, such that every other
edge of $H_u$ has at most one vertex in $V$, and
$|W| \le 4 r^2 D^2 (|V| + r |V| D)$. -/
def UELemma44Statement : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (D : ℕ), 1 ≤ D →
  ∀ {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι] (E : ι → Finset V) (s : Finset ι),
    UEIsLinearFam E s → (∀ i ∈ s, 1 ≤ #(E i) ∧ #(E i) ≤ r) → (∀ v, UEmdegree E s v ≤ D) →
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (emb : V ↪ W) (Hu : Finset (Finset W))
    (tr : ι → Finset W),
    IsLinear Hu ∧ (∀ e ∈ Hu, #e = r) ∧ (∀ w, degree Hu w = D) ∧
    Set.InjOn tr s ∧ (∀ i ∈ s, tr i ∈ Hu ∧ UErestrict emb (tr i) = E i) ∧
    (∀ e ∈ Hu, (∃ i ∈ s, tr i = e) ∨ #(UErestrict emb e) ≤ 1) ∧
    Fintype.card W ≤ 4 * r ^ 2 * D ^ 2 * (Fintype.card V + r * Fintype.card V * D)

namespace UE

section Counting

/-- Exactly $m$ elements of `Fin r` have value below $m \le r$. -/
theorem card_filter_fin_val_lt {r m : ℕ} (hm : m ≤ r) :
    #(univ.filter fun k : Fin r => (k : ℕ) < m) = m := by
  calc #(univ.filter fun k : Fin r => (k : ℕ) < m) = #(range m) := by
        refine card_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_
        · intro k hk
          simpa using hk
        · intro a _ b _ h
          exact Fin.ext h
        · intro k hk
          rw [mem_range] at hk
          exact ⟨⟨k, by omega⟩, by simpa using hk, rfl⟩
    _ = m := card_range m

/-- Exactly $m$ elements of `ZMod p` have value below $m \le p$. -/
theorem card_filter_zmod_val_lt {p m : ℕ} [NeZero p] (hm : m ≤ p) :
    #(univ.filter fun b : ZMod p => b.val < m) = m := by
  calc #(univ.filter fun b : ZMod p => b.val < m) = #(range m) := by
        refine card_bij (fun b _ => b.val) ?_ ?_ ?_
        · intro b hb
          simpa using hb
        · intro a _ b _ h
          exact ZMod.val_injective p h
        · intro k hk
          rw [mem_range] at hk
          have hval : ((k : ZMod p)).val = k := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          exact ⟨(k : ZMod p), by simpa [hval] using hk, hval⟩
    _ = m := card_range m

end Counting

section Gadget

/-- **Line of the transversal design.** For $a, b \in \mathbb{Z}/p$, the line
$\{(i, a + b i) : 0 \le i < r\} \subseteq \{0, \dots, r - 1\} \times \mathbb{Z}/p$. -/
def line (r p : ℕ) (a b : ZMod p) : Finset (Fin r × ZMod p) :=
  univ.map ⟨fun i => (i, a + b * ((i : ℕ) : ZMod p)), fun _ _ h => (Prod.ext_iff.1 h).1⟩

/-- A point $(i, c)$ lies on the line with parameters $(a, b)$ iff $c = a + b i$. -/
theorem mem_line {r p : ℕ} {a b : ZMod p} {q : Fin r × ZMod p} :
    q ∈ line r p a b ↔ q.2 = a + b * ((q.1 : ℕ) : ZMod p) := by
  constructor
  · intro hq
    simp only [line, mem_map, mem_univ, true_and] at hq
    obtain ⟨i, rfl⟩ := hq
    rfl
  · intro h
    simp only [line, mem_map, mem_univ, true_and]
    exact ⟨q.1, Prod.ext rfl h.symm⟩

/-- Every line has exactly $r$ points. -/
theorem card_line (r p : ℕ) (a b : ZMod p) : #(line r p a b) = r := by
  simp [line]

/-- Two lines through two points with distinct first coordinates coincide: if $r \le p$, $p$ is
prime, $j \ne j'$ and $a + b j = a' + b' j$, $a + b j' = a' + b' j'$ in $\mathbb{Z}/p$, then
$a = a'$ and $b = b'$. -/
theorem eq_of_two_mem_line {r p : ℕ} [Fact p.Prime] (hrp : r ≤ p) {a b a' b' : ZMod p}
    {j j' : Fin r} (hj : j ≠ j')
    (h1 : a + b * ((j : ℕ) : ZMod p) = a' + b' * ((j : ℕ) : ZMod p))
    (h2 : a + b * ((j' : ℕ) : ZMod p) = a' + b' * ((j' : ℕ) : ZMod p)) :
    a = a' ∧ b = b' := by
  have hne : ((j : ℕ) : ZMod p) - ((j' : ℕ) : ZMod p) ≠ 0 := by
    intro h
    apply hj
    rw [sub_eq_zero] at h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext this
  have hmul : (b - b') * (((j : ℕ) : ZMod p) - ((j' : ℕ) : ZMod p)) = 0 := by
    linear_combination h1 - h2
  have hb : b = b' := sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hne)
  subst hb
  exact ⟨add_right_cancel h1, rfl⟩

end Gadget

section Construction

variable {V : Type u} {ι : Type v}

/-- The vertices of the padded hypergraph: the original vertices and $r$ padding vertices per
edge. -/
abbrev Vert (V : Type u) (s : Finset ι) (r : ℕ) : Type (max u v) := V ⊕ (s × Fin r)

/-- The clone labels: points of the transversal design. -/
abbrev Pt (r p : ℕ) : Type := Fin r × ZMod p

/-- The vertices of the uniform hypergraph: one clone of each padded vertex per point. -/
abbrev Big (V : Type u) (s : Finset ι) (r p : ℕ) : Type (max u v) := Vert V s r × Pt r p

/-- The edge indices: a copy of each padded edge per point, and a line per padded vertex. -/
abbrev Idx (V : Type u) (s : Finset ι) (r p : ℕ) : Type (max u v) :=
  (s × Pt r p) ⊕ (Vert V s r × ZMod p × ZMod p)

/-- **Padded edge.** The edge $E_i$ together with the padding vertices $(i, k)$ for
$k < r - |E_i|$. -/
def pad (E : ι → Finset V) (s : Finset ι) (r : ℕ) (i : s) : Finset (Vert V s r) :=
  (E i).disjSum (({i} : Finset s) ×ˢ (univ.filter fun k : Fin r => (k : ℕ) < r - #(E i)))

/-- An original vertex lies in the padded edge $i$ iff it lies in $E_i$. -/
theorem inl_mem_pad {E : ι → Finset V} {s : Finset ι} {r : ℕ} {i : s} {v : V} :
    (Sum.inl v : Vert V s r) ∈ pad E s r i ↔ v ∈ E i := by
  simp [pad]

/-- The padding vertex $(i', k)$ lies in the padded edge $i$ iff $i' = i$ and
$k < r - |E_i|$. -/
theorem inr_mem_pad {E : ι → Finset V} {s : Finset ι} {r : ℕ} {i i' : s} {k : Fin r} :
    (Sum.inr (i', k) : Vert V s r) ∈ pad E s r i ↔ i' = i ∧ (k : ℕ) < r - #(E i) := by
  rw [pad, inr_mem_disjSum, mem_product, mem_singleton, mem_filter]
  simp only [mem_univ, true_and]

/-- A padded edge has exactly $r$ vertices when $|E_i| \le r$. -/
theorem card_pad {E : ι → Finset V} {s : Finset ι} {r : ℕ} {i : s} (h : #(E i) ≤ r) :
    #(pad E s r i) = r := by
  rw [pad, card_disjSum, card_product, card_singleton, one_mul,
    card_filter_fin_val_lt (Nat.sub_le _ _)]
  omega

/-- A common vertex of two distinct padded edges is an original vertex lying in both edges. -/
theorem exists_of_mem_pad_mem_pad {E : ι → Finset V} {s : Finset ι} {r : ℕ} {i i' : s}
    {x : Vert V s r} (h : x ∈ pad E s r i) (h' : x ∈ pad E s r i') (hne : i ≠ i') :
    ∃ v, x = Sum.inl v ∧ v ∈ E i ∧ v ∈ E i' := by
  rcases x with v | ⟨i'', k⟩
  · exact ⟨v, rfl, inl_mem_pad.1 h, inl_mem_pad.1 h'⟩
  · rw [inr_mem_pad] at h h'
    exact absurd (h.1.symm.trans h'.1) hne

/-- **Copy of a padded edge.** The clone at the point $t$ of the padded edge of index $i$. -/
def copyEdge (E : ι → Finset V) (s : Finset ι) (r p : ℕ) (i : s) (t : Pt r p) :
    Finset (Big V s r p) :=
  (pad E s r i).map ⟨fun x => (x, t), fun _ _ h => (Prod.ext_iff.1 h).1⟩

/-- **Gadget edge.** The line with parameters $(a, b)$ among the clones of the vertex $x$. -/
def gadgetEdge {s : Finset ι} {r p : ℕ} (x : Vert V s r) (a b : ZMod p) : Finset (Big V s r p) :=
  (line r p a b).map ⟨fun q => (x, q), fun _ _ h => (Prod.ext_iff.1 h).2⟩

/-- A vertex $(x, t')$ lies in the copy at $t$ of the padded edge $i$ iff $x$ lies in the padded
edge and $t' = t$. -/
theorem mem_copyEdge {E : ι → Finset V} {s : Finset ι} {r p : ℕ} {i : s} {t : Pt r p}
    {w : Big V s r p} : w ∈ copyEdge E s r p i t ↔ w.1 ∈ pad E s r i ∧ w.2 = t := by
  simp only [copyEdge, mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, ht⟩
    exact ⟨w.1, hx, Prod.ext rfl ht.symm⟩

/-- A vertex $(y, q)$ lies in the gadget edge of $x$ with parameters $(a, b)$ iff $y = x$ and $q$
lies on the line with parameters $(a, b)$. -/
theorem mem_gadgetEdge {s : Finset ι} {r p : ℕ} {x : Vert V s r} {a b : ZMod p}
    {w : Big V s r p} : w ∈ gadgetEdge x a b ↔ w.1 = x ∧ w.2 ∈ line r p a b := by
  simp only [gadgetEdge, mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨rfl, hq⟩
  · rintro ⟨hx, hq⟩
    exact ⟨w.2, hq, Prod.ext hx.symm rfl⟩

/-- **Edges of the uniform hypergraph.** Copies of padded edges and gadget lines. -/
def edge (E : ι → Finset V) (s : Finset ι) (r p : ℕ) : Idx V s r p → Finset (Big V s r p)
  | Sum.inl it => copyEdge E s r p it.1 it.2
  | Sum.inr q => gadgetEdge q.1 q.2.1 q.2.2

/-- Every edge of the construction has exactly $r$ vertices. -/
theorem card_edge {E : ι → Finset V} {s : Finset ι} {r p : ℕ} (hcard : ∀ i ∈ s, #(E i) ≤ r)
    (j : Idx V s r p) : #(edge E s r p j) = r := by
  rcases j with ⟨i, t⟩ | ⟨x, a, b⟩
  · simp only [edge, copyEdge, card_map]
    exact card_pad (hcard i i.2)
  · simp only [edge, gadgetEdge, card_map]
    exact card_line r p a b

/-- Two distinct edges of the construction share at most one vertex. -/
theorem card_inter_edge_le_one [DecidableEq V] [DecidableEq ι] {E : ι → Finset V}
    {s : Finset ι} {r p : ℕ} [Fact p.Prime]
    (hrp : r ≤ p) (hlin : UEIsLinearFam E s) {j j' : Idx V s r p} (hjj : j ≠ j') :
    #(edge E s r p j ∩ edge E s r p j') ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu w hw
  rw [mem_inter] at hu hw
  rcases j with ⟨i, t⟩ | ⟨x, a, b⟩ <;> rcases j' with ⟨i', t'⟩ | ⟨x', a', b'⟩
  · simp only [edge, mem_copyEdge] at hu hw
    obtain ⟨⟨hu1, hu2⟩, hu1', hu2'⟩ := hu
    obtain ⟨⟨hw1, -⟩, hw1', hw2'⟩ := hw
    have hii : i ≠ i' := by
      rintro rfl
      exact hjj (by rw [← hu2, hu2'])
    obtain ⟨v1, hv1, hv1E, hv1E'⟩ := exists_of_mem_pad_mem_pad hu1 hu1' hii
    obtain ⟨v2, hv2, hv2E, hv2E'⟩ := exists_of_mem_pad_mem_pad hw1 hw1' hii
    have hv : v1 = v2 :=
      Finset.card_le_one.1 (hlin i i.2 i' i'.2 (fun h => hii (Subtype.ext h))) v1
        (mem_inter.2 ⟨hv1E, hv1E'⟩) v2 (mem_inter.2 ⟨hv2E, hv2E'⟩)
    exact Prod.ext (by rw [hv1, hv2, hv]) (hu2'.trans hw2'.symm)
  · simp only [edge, mem_copyEdge, mem_gadgetEdge] at hu hw
    exact Prod.ext (hu.2.1.trans hw.2.1.symm) (hu.1.2.trans hw.1.2.symm)
  · simp only [edge, mem_copyEdge, mem_gadgetEdge] at hu hw
    exact Prod.ext (hu.1.1.trans hw.1.1.symm) (hu.2.2.trans hw.2.2.symm)
  · simp only [edge, mem_gadgetEdge, mem_line] at hu hw
    obtain ⟨⟨hux, hul⟩, hux', hul'⟩ := hu
    obtain ⟨⟨hwx, hwl⟩, -, hwl'⟩ := hw
    by_cases hj : u.2.1 = w.2.1
    · exact Prod.ext (hux.trans hwx.symm) (Prod.ext hj (by rw [hul, hwl, hj]))
    · exfalso
      obtain ⟨ha, hb⟩ := eq_of_two_mem_line hrp hj (hul.symm.trans hul') (hwl.symm.trans hwl')
      exact hjj (by rw [← hux, hux', ha, hb])

/-- Distinct edge indices give distinct edges, since edges have $r \ge 2$ vertices and distinct
indices give edges sharing at most one vertex. -/
theorem edge_injective [DecidableEq V] {E : ι → Finset V} {s : Finset ι} {r p : ℕ}
    [Fact p.Prime] (hr : 2 ≤ r) (hrp : r ≤ p) (hlin : UEIsLinearFam E s)
    (hcard : ∀ i ∈ s, #(E i) ≤ r) : Function.Injective (edge E s r p) := by
  classical
  intro j j' h
  by_contra hne
  have := card_inter_edge_le_one hrp hlin hne
  rw [h, inter_self, card_edge hcard] at this
  omega

/-- The degree of a padded vertex in the padded hypergraph. -/
def padDeg [DecidableEq V] [DecidableEq ι] (E : ι → Finset V) (s : Finset ι) (r : ℕ)
    (x : Vert V s r) : ℕ :=
  #(univ.filter fun i : s => x ∈ pad E s r i)

/-- The prescribed degree: $\tau(v)$ on original vertices and $D$ on padding vertices. -/
def target {s : Finset ι} {r : ℕ} (τ : V → ℕ) (D : ℕ) : Vert V s r → ℕ
  | Sum.inl v => τ v
  | Sum.inr _ => D

/-- The degree of the gadget on the clones of $x$: the prescribed degree minus the padded
degree. -/
def gap [DecidableEq V] [DecidableEq ι] (E : ι → Finset V) (s : Finset ι) (r : ℕ) (τ : V → ℕ)
    (D : ℕ) (x : Vert V s r) : ℕ :=
  target τ D x - padDeg E s r x

/-- The edge indices used: every copy of every padded edge, and the lines with slopes of value
below the gap at each vertex. -/
def idxSet [Fintype V] [DecidableEq V] [DecidableEq ι] (E : ι → Finset V) (s : Finset ι)
    (r p : ℕ) [NeZero p] (τ : V → ℕ) (D : ℕ) :
    Finset (Idx V s r p) :=
  (univ : Finset (s × Pt r p)).disjSum
    (univ.filter fun q : Vert V s r × ZMod p × ZMod p => q.2.2.val < gap E s r τ D q.1)

/-- The padded degree of an original vertex is its degree in the family. -/
theorem padDeg_inl [DecidableEq V] [DecidableEq ι] {E : ι → Finset V} {s : Finset ι} {r : ℕ}
    (v : V) :
    padDeg E s r (Sum.inl v) = UEmdegree E s v := by
  simp only [padDeg, inl_mem_pad, UEmdegree]
  refine card_bij (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    exact mem_filter.2 ⟨i.2, hi⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro i hi
    obtain ⟨his, hiv⟩ := mem_filter.1 hi
    exact ⟨⟨i, his⟩, by simpa using hiv, rfl⟩

/-- A padding vertex lies in at most one padded edge. -/
theorem padDeg_inr_le_one [DecidableEq V] [DecidableEq ι] {E : ι → Finset V} {s : Finset ι}
    {r : ℕ} (y : s × Fin r) :
    padDeg E s r (Sum.inr y) ≤ 1 := by
  rw [padDeg, Finset.card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  rw [inr_mem_pad] at ha hb
  exact ha.1.symm.trans hb.1

/-- The degree of every vertex of the construction is its prescribed degree. -/
theorem degree_image_edge [Fintype V] [DecidableEq V] [DecidableEq ι] {E : ι → Finset V}
    {s : Finset ι} {r p : ℕ}
    [Fact p.Prime] [NeZero p] (hr : 2 ≤ r) (hrp : r ≤ p) (hlin : UEIsLinearFam E s)
    (hcard : ∀ i ∈ s, #(E i) ≤ r) {τ : V → ℕ} {D : ℕ} (hD : 1 ≤ D) (hDp : D ≤ p)
    (hτ : ∀ v, UEmdegree E s v ≤ τ v) (hτD : ∀ v, τ v ≤ D) (w : Big V s r p) :
    degree ((idxSet E s r p τ D).image (edge E s r p)) w = target τ D w.1 := by
  have hinj := edge_injective hr hrp hlin hcard (p := p)
  have hle : padDeg E s r w.1 ≤ target τ D w.1 := by
    rcases w with ⟨v | y, t⟩
    · simpa [padDeg_inl, target] using hτ v
    · simpa [target] using (padDeg_inr_le_one y).trans hD
  have htp : target τ D w.1 ≤ p := by
    rcases w with ⟨v | y, t⟩
    · exact (hτD v).trans hDp
    · exact hDp
  unfold degree
  rw [filter_image, card_image_of_injective _ hinj]
  have hsplit : (idxSet E s r p τ D).filter (fun j => w ∈ edge E s r p j) =
      ((univ : Finset (s × Pt r p)).filter fun it => w ∈ copyEdge E s r p it.1 it.2).disjSum
        ((univ.filter fun q : Vert V s r × ZMod p × ZMod p => q.2.2.val < gap E s r τ D q.1).filter
          fun q => w ∈ gadgetEdge q.1 q.2.1 q.2.2) := by
    ext j
    rcases j with it | q <;>
      simp only [idxSet, mem_filter, inl_mem_disjSum, inr_mem_disjSum, mem_univ, true_and] <;>
      rfl
  rw [hsplit, card_disjSum]
  have h1 : ((univ : Finset (s × Pt r p)).filter fun it => w ∈ copyEdge E s r p it.1 it.2) =
      (univ.filter fun i : s => w.1 ∈ pad E s r i) ×ˢ {w.2} := by
    ext ⟨i, t⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, mem_copyEdge]
    exact and_congr_right fun _ => eq_comm
  have h2 : #((univ.filter fun q : Vert V s r × ZMod p × ZMod p =>
      q.2.2.val < gap E s r τ D q.1).filter fun q => w ∈ gadgetEdge q.1 q.2.1 q.2.2) =
      #(univ.filter fun b : ZMod p => b.val < gap E s r τ D w.1) := by
    refine card_bij (fun q _ => q.2.2) ?_ ?_ ?_
    · intro q hq
      simp only [mem_filter, mem_univ, true_and, mem_gadgetEdge] at hq ⊢
      rw [hq.2.1]
      exact hq.1
    · intro q hq q' hq' hb
      simp only [mem_filter, mem_univ, true_and, mem_gadgetEdge, mem_line] at hq hq'
      have hx : q.1 = q'.1 := hq.2.1.symm.trans hq'.2.1
      have hl := hq.2.2
      rw [hb] at hl
      have ha : q.2.1 = q'.2.1 := add_right_cancel (hl.symm.trans hq'.2.2)
      exact Prod.ext hx (Prod.ext ha hb)
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      refine ⟨(w.1, w.2.2 - b * ((w.2.1 : ℕ) : ZMod p), b), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, mem_gadgetEdge, mem_line]
      exact ⟨hb, by ring⟩
  rw [h1, card_product, card_singleton, mul_one, h2,
    card_filter_zmod_val_lt (m := gap E s r τ D w.1) (by unfold gap; omega)]
  change padDeg E s r w.1 + (target τ D w.1 - padDeg E s r w.1) = target τ D w.1
  omega

end Construction

section Main

variable {V : Type u} {ι : Type v} [Fintype V]

/-- **Embedding into a uniform linear hypergraph with prescribed degrees.** Let $r \ge 2$,
$D \ge 1$, and let $(E_i)_{i \in s}$ be a linear multi-hypergraph on a finite type $V$ with
$1 \le |E_i| \le r$ for all $i \in s$. Let $\tau : V \to \mathbb{N}$ satisfy
$d(v) \le \tau(v) \le D$ for every $v$, where $d(v)$ is the degree of $v$. Then there are a finite
type $W$, an embedding $V \hookrightarrow W$, an $r$-uniform linear hypergraph $H_u$ on $W$ and
edges $t_i \in H_u$ ($i \in s$, pairwise distinct) such that the trace of $t_i$ on $V$ is $E_i$,
every edge of $H_u$ other than the $t_i$ has at most one vertex in $V$, every $v \in V$ has degree
$\tau(v)$ in $H_u$, every vertex of $W$ has degree $D$ or $\tau(v)$ for some $v \in V$, and
$|W| \le (|V| + r |s|) \cdot r \cdot 2\max(r, D)$.

This is the construction behind Lemma 4.4 of Kang, Kelly, Kühn, Methuku and Osthus, with the
paper's Steiner-system gadget replaced by an exactly regular transversal design. -/
theorem exists_uniform_embedding_of_target [DecidableEq V] (r : ℕ) (hr : 2 ≤ r) (D : ℕ) (hD : 1 ≤ D)
    (E : ι → Finset V) (s : Finset ι) (hlin : UEIsLinearFam E s)
    (hcard : ∀ i ∈ s, 1 ≤ #(E i) ∧ #(E i) ≤ r) (τ : V → ℕ)
    (hτ : ∀ v, UEmdegree E s v ≤ τ v) (hτD : ∀ v, τ v ≤ D) :
    ∃ (W : Type (max u v)) (_ : Fintype W) (_ : DecidableEq W) (emb : V ↪ W)
      (Hu : Finset (Finset W)) (tr : ι → Finset W),
      IsLinear Hu ∧ (∀ e ∈ Hu, #e = r) ∧
      (∀ v, degree Hu (emb v) = τ v) ∧ (∀ w, degree Hu w = D ∨ ∃ v, degree Hu w = τ v) ∧
      Set.InjOn tr s ∧ (∀ i ∈ s, tr i ∈ Hu ∧ UErestrict emb (tr i) = E i) ∧
      (∀ e ∈ Hu, (∃ i ∈ s, tr i = e) ∨ #(UErestrict emb e) ≤ 1) ∧
      Fintype.card W ≤ (Fintype.card V + r * #s) * (r * (2 * max r D)) := by
  classical
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (max r D) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hrp : r ≤ p := by omega
  have hDp : D ≤ p := by omega
  have hcard' : ∀ i ∈ s, #(E i) ≤ r := fun i hi => (hcard i hi).2
  have hinj := edge_injective hr hrp hlin hcard' (p := p)
  let t0 : Pt r p := (⟨0, by omega⟩, 0)
  let emb : V ↪ Big V s r p := ⟨fun v => (Sum.inl v, t0), fun a b h => by
    simpa using (Prod.ext_iff.1 h).1⟩
  let Hu := (idxSet E s r p τ D).image (edge E s r p)
  let tr : ι → Finset (Big V s r p) := fun i =>
    if h : i ∈ s then edge E s r p (Sum.inl (⟨i, h⟩, t0)) else ∅
  have htr_eq : ∀ i (hi : i ∈ s), tr i = edge E s r p (Sum.inl (⟨i, hi⟩, t0)) := by
    intro i hi
    simp [tr, hi]
  have hdeg := degree_image_edge hr hrp hlin hcard' hD hDp hτ hτD (p := p)
  refine ⟨Big V s r p, inferInstance, inferInstance, emb, Hu, tr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he f hf hef
    obtain ⟨j, -, rfl⟩ := mem_image.1 he
    obtain ⟨j', -, rfl⟩ := mem_image.1 hf
    exact card_inter_edge_le_one hrp hlin (fun h => hef (h ▸ rfl))
  · intro e he
    obtain ⟨j, -, rfl⟩ := mem_image.1 he
    exact card_edge hcard' j
  · intro v
    exact hdeg (emb v)
  · rintro ⟨x | y, t⟩
    · exact Or.inr ⟨x, hdeg _⟩
    · exact Or.inl (hdeg _)
  · intro i hi i' hi' h
    rw [htr_eq i hi, htr_eq i' hi'] at h
    have := hinj h
    simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at this
    exact congrArg Subtype.val this
  · intro i hi
    refine ⟨?_, ?_⟩
    · rw [htr_eq i hi]
      exact mem_image_of_mem _ (by simp [idxSet])
    · ext v
      rw [htr_eq i hi]
      simp only [UErestrict, mem_filter, mem_univ, true_and, edge, mem_copyEdge]
      exact ⟨fun h => inl_mem_pad.1 h.1, fun h => ⟨inl_mem_pad.2 h, rfl⟩⟩
  · intro e he
    obtain ⟨j, -, rfl⟩ := mem_image.1 he
    rcases j with ⟨i, t⟩ | ⟨x, a, b⟩
    · by_cases ht : t = t0
      · subst ht
        exact Or.inl ⟨i.1, i.2, by rw [htr_eq i.1 i.2]⟩
      · refine Or.inr (Finset.card_le_one.2 fun v hv _ _ => absurd ?_ ht)
        simp only [UErestrict, mem_filter, mem_univ, true_and, edge, mem_copyEdge, emb] at hv
        exact hv.2.symm
    · refine Or.inr (Finset.card_le_one.2 fun v1 h1 v2 h2 => ?_)
      simp only [UErestrict, mem_filter, mem_univ, true_and, edge, mem_gadgetEdge, emb] at h1 h2
      exact Sum.inl.inj (h1.1.trans h2.1.symm)
  · have hcardW : Fintype.card (Big V s r p) = (Fintype.card V + #s * r) * (r * p) := by
      simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, ZMod.card]
    rw [hcardW, mul_comm (#s) r]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)

/-- In a multi-hypergraph with nonempty edges and degrees at most $D$, there are at most
$|V| D$ edges. -/
theorem card_le_card_mul_of_mdegree_le [DecidableEq V] (E : ι → Finset V) (s : Finset ι)
    (hne : ∀ i ∈ s, 1 ≤ #(E i)) {D : ℕ} (hΔ : ∀ v, UEmdegree E s v ≤ D) :
    #s ≤ Fintype.card V * D := by
  have hsum : ∑ i ∈ s, #(E i) = ∑ v : V, UEmdegree E s v := by
    have h1 : ∀ i, #(E i) = ∑ v : V, if v ∈ E i then 1 else 0 := by
      intro i
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    simp only [h1, UEmdegree, card_filter]
    exact sum_comm
  calc #s = #s • 1 := by simp
    _ ≤ ∑ i ∈ s, #(E i) := card_nsmul_le_sum s _ 1 hne
    _ = ∑ v : V, UEmdegree E s v := hsum
    _ ≤ (univ : Finset V).card • D := sum_le_card_nsmul _ _ D fun v _ => hΔ v
    _ = Fintype.card V * D := by simp

/-- **Lemma 4.4, exact-degree form** (Kang, Kelly, Kühn, Methuku and Osthus, strengthened):
`UELemma44Statement` holds. -/
theorem lemma44Statement_holds : UELemma44Statement := by
  intro r hr D hD V ι _ _ _ E s hlin hcard hΔ
  obtain ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hdegV, hdeg, hinj, htr, hrest, hcardW⟩ :=
    exists_uniform_embedding_of_target r hr D hD E s hlin hcard (fun _ => D) hΔ (fun _ => le_rfl)
  refine ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, fun w => ?_, hinj, htr, hrest, ?_⟩
  · rcases hdeg w with h | ⟨_, h⟩ <;> exact h
  · have hs := card_le_card_mul_of_mdegree_le E s (fun i hi => (hcard i hi).1) hΔ
    have hmax : max r D ≤ r * D :=
      max_le (Nat.le_mul_of_pos_right r (by omega)) (Nat.le_mul_of_pos_left D (by omega))
    have hDD : D ≤ D ^ 2 := by nlinarith
    calc Fintype.card W ≤ (Fintype.card V + r * #s) * (r * (2 * max r D)) := hcardW
      _ ≤ (Fintype.card V + r * (Fintype.card V * D)) * (r * (2 * (r * D))) := by
          gcongr
      _ = (Fintype.card V + r * Fintype.card V * D) * (2 * r ^ 2 * D) := by ring
      _ ≤ (Fintype.card V + r * Fintype.card V * D) * (4 * r ^ 2 * D ^ 2) := by
          gcongr
          · omega
      _ = 4 * r ^ 2 * D ^ 2 * (Fintype.card V + r * Fintype.card V * D) := by ring

/-- The multiset restriction of a hypergraph consists of the distinguished traces and of
one-vertex traces: if the edges $t_i \in H_u$ ($i \in s$) are pairwise distinct with trace
$E_i \neq \emptyset$ on $V$, and every other edge of $H_u$ has at most one vertex in $V$, then
$H_u|_V = \{E_i : i \in s\} + R$ as multisets, where every member of $R$ has exactly one vertex. -/
theorem exists_restrictMulti_eq {W : Type*} [DecidableEq W] (emb : V ↪ W)
    (E : ι → Finset V) (s : Finset ι) (Hu : Finset (Finset W)) (tr : ι → Finset W)
    (hne : ∀ i ∈ s, 1 ≤ #(E i)) (hinj : Set.InjOn tr s)
    (htr : ∀ i ∈ s, tr i ∈ Hu ∧ UErestrict emb (tr i) = E i)
    (hrest : ∀ e ∈ Hu, (∃ i ∈ s, tr i = e) ∨ #(UErestrict emb e) ≤ 1) :
    ∃ R : Multiset (Finset V), UErestrictMulti emb Hu = s.val.map E + R ∧ ∀ e ∈ R, #e = 1 := by
  set A := s.image tr with hA
  have hAH : A ⊆ Hu := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    exact (htr i hi).1
  have hval : Hu.val = (s.val.map tr) + (Hu.filter fun e => e ∉ A).val := by
    rw [← image_val_of_injOn hinj, ← hA]
    have hfA : Hu.filter (fun e => e ∈ A) = A := by
      rw [filter_mem_eq_inter, inter_eq_right.2 hAH]
    conv_lhs => rw [← Multiset.filter_add_not (fun e => e ∈ A) Hu.val]
    rw [← filter_val, hfA, filter_val]
  refine ⟨((Hu.filter fun e => e ∉ A).val.map (UErestrict emb)).filter fun e => e.Nonempty,
    ?_, ?_⟩
  · rw [UErestrictMulti, hval, Multiset.map_add, Multiset.filter_add, Multiset.map_map]
    congr 1
    rw [Multiset.filter_eq_self.2]
    · exact Multiset.map_congr rfl fun i hi => (htr i hi).2
    · intro e he
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 he
      simp only [Function.comp_apply, (htr i hi).2]
      exact card_pos.1 (hne i hi)
  · intro e he
    obtain ⟨he, hene⟩ := Multiset.mem_filter.1 he
    obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 he
    obtain ⟨hfH, hfA⟩ := mem_filter.1 hf
    rcases hrest f hfH with ⟨i, hi, rfl⟩ | h
    · exact absurd (mem_image_of_mem tr hi) hfA
    · exact le_antisymm h (card_pos.2 hene)

/-- **Lemma 4.4** (Kang, Kelly, Kühn, Methuku and Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Lemma 4.4), with explicit constants. Let $r \ge 2$, $C \ge 0$ and $D \ge 4r$, and let
$H = (E_i)_{i \in s}$ be a linear multi-hypergraph on a finite type $V$ with $N = |V|$ vertices,
with $1 \le |E_i| \le r$ for all $i$ and maximum degree at most $D$. Then there is an $r$-uniform
linear hypergraph $H_u$ on a finite type $W \supseteq V$ such that
* (4.4.1) $H \subseteq H_u|_{V}$ and every member of $H_u|_V \setminus H$ is a singleton
  (as multisets);
* (4.4.2) $D - C \le d_{H_u}(w) \le D$ for every $w \in W$, and $d_{H_u}(v) = d_H(v)$ for every
  $v \in V$ with $d_H(v) \ge D - C$;
* (4.4.3) $|W| \le r (r-1)^2 D^3 N$.

The paper assumes $r \ge 3$ and $N, C, D$ large in terms of $r$; here $N$ and $C$ are arbitrary
and $D \ge 4r$ suffices. Edges are assumed nonempty. -/
theorem exists_almost_regular_uniform_embedding [DecidableEq V] (r : ℕ) (hr : 2 ≤ r) (C D : ℕ)
    (hD : 4 * r ≤ D)
    (E : ι → Finset V) (s : Finset ι) (hlin : UEIsLinearFam E s)
    (hcard : ∀ i ∈ s, 1 ≤ #(E i) ∧ #(E i) ≤ r) (hΔ : ∀ v, UEmdegree E s v ≤ D) :
    ∃ (W : Type (max u v)) (_ : Fintype W) (_ : DecidableEq W) (emb : V ↪ W)
      (Hu : Finset (Finset W)),
      IsLinear Hu ∧ (∀ e ∈ Hu, #e = r) ∧
      s.val.map E ≤ UErestrictMulti emb Hu ∧
      (∀ e ∈ UErestrictMulti emb Hu - s.val.map E, #e = 1) ∧
      (∀ w, D - C ≤ degree Hu w ∧ degree Hu w ≤ D) ∧
      (∀ v, D - C ≤ UEmdegree E s v → degree Hu (emb v) = UEmdegree E s v) ∧
      Fintype.card W ≤ r * (r - 1) ^ 2 * D ^ 3 * Fintype.card V := by
  let τ : V → ℕ := fun v => if D - C ≤ UEmdegree E s v then UEmdegree E s v else D
  have hτ : ∀ v, UEmdegree E s v ≤ τ v := by
    intro v
    simp only [τ]
    split_ifs
    · exact le_rfl
    · exact hΔ v
  have hτD : ∀ v, τ v ≤ D := by
    intro v
    simp only [τ]
    split_ifs
    · exact hΔ v
    · exact le_rfl
  have hτC : ∀ v, D - C ≤ τ v := by
    intro v
    simp only [τ]
    split_ifs with h
    · exact h
    · omega
  obtain ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hdegV, hdeg, hinj, htr, hrest, hcardW⟩ :=
    exists_uniform_embedding_of_target r hr D (by omega) E s hlin hcard τ hτ hτD
  obtain ⟨R, hR, hR1⟩ :=
    exists_restrictMulti_eq emb E s Hu tr (fun i hi => (hcard i hi).1) hinj htr hrest
  refine ⟨W, hW, hWd, emb, Hu, hlinU, hunif, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR]
    exact Multiset.le_add_right _ _
  · rw [hR, add_tsub_cancel_left]
    exact hR1
  · intro w
    rcases hdeg w with h | ⟨v, h⟩
    · rw [h]
      omega
    · rw [h]
      exact ⟨hτC v, hτD v⟩
  · intro v hv
    rw [hdegV v]
    simp only [τ, hv, ↓reduceIte]
  · have hs := card_le_card_mul_of_mdegree_le E s (fun i hi => (hcard i hi).1) hΔ
    have hmax : max r D = D := max_eq_right (by omega)
    rw [hmax] at hcardW
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega]
    set N := Fintype.card V
    have hkey : 2 * D * (1 + (m + 2) * D) ≤ (m + 1) ^ 2 * D ^ 3 := by
      have h1 : D ^ 3 ≤ (m + 1) ^ 2 * D ^ 3 :=
        Nat.le_mul_of_pos_left _ (by positivity)
      have h2 : 4 * (m + 2) * D ^ 2 ≤ D ^ 3 := by
        calc 4 * (m + 2) * D ^ 2 ≤ D * D ^ 2 := Nat.mul_le_mul_right _ hD
          _ = D ^ 3 := by ring
      have h3 : D ≤ (m + 2) * D ^ 2 := by nlinarith
      nlinarith
    calc Fintype.card W ≤ (N + (m + 2) * #s) * ((m + 2) * (2 * D)) := hcardW
      _ ≤ (N + (m + 2) * (N * D)) * ((m + 2) * (2 * D)) := by gcongr
      _ = (m + 2) * N * (2 * D * (1 + (m + 2) * D)) := by ring
      _ ≤ (m + 2) * N * ((m + 1) ^ 2 * D ^ 3) := by gcongr
      _ = (m + 2) * (m + 1) ^ 2 * D ^ 3 * N := by ring

end Main

end UE

end MathlibExt.Combinatorics.LinearHypergraph
