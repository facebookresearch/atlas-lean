/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Nibble
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Support
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Random
public import MathlibExt.Combinatorics.LinearHypergraph.UniformEmbedding
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The nibble lemma

This file proves Lemma 8.1 (the nibble lemma) of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618
(arXiv:2101.04698), from Corollary 4.3.

Following the paper, the hypergraph $H'$ of small edges is embedded into an $r$-uniform linear
hypergraph $H_{\mathrm{unif}}$ (Lemma 4.4, here with prescribed degrees, so that every edge of
$H_{\mathrm{unif}}$ through an original vertex is the image of an edge of $H'$). Then
$H_{\mathrm{unif}}$ is turned into the $(r+1)$-uniform auxiliary hypergraph $H_{\mathrm{aux}}$
whose vertices are the edges of $H_{\mathrm{unif}}$ and $D$ disjoint copies of its vertex set,
with an edge $\{f\} \cup f^{(i)}$ for every edge $f$ and colour $i$ such that $f$ avoids
$V(M_i)$. A pseudorandom matching of $H_{\mathrm{aux}}$ from Corollary 4.3 decodes into the
matchings $N_1, \dots, N_D$.

## Main definitions

* `auxEdge f i`: the edge $\{f\} \cup f^{(i)}$ of the auxiliary hypergraph.
* `auxGraph Hu B`, `auxSupport Hu B`: the auxiliary hypergraph for the forbidden sets $B_i$ and
  its set of vertices.

## Main results

* `exists_nibble_embedding`: the embedding into a uniform linear hypergraph used here.
* `lemma_8_1`: Lemma 8.1, from Corollary 4.3.
-/

@[expose] public section

open Filter Finset Topology

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

/-! ### Elementary estimates -/

/-- If $|a - \gamma x| \le c x$ whenever $x \ge T$, and $0 \le a \le x$, $0 \le \gamma \le 1$,
then $|a - \gamma x| \le c x + T$ always. -/
private theorem abs_sub_le_of_large {a x γ c T : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hc : 0 ≤ c) (hT : 0 ≤ T) (h : T ≤ x → |a - γ * x| ≤ c * x) :
    |a - γ * x| ≤ c * x + T := by
  have hx : 0 ≤ x := ha.trans hax
  have h1 : γ * x ≤ x := mul_le_of_le_one_left hx hγ1
  have h2 : 0 ≤ γ * x := mul_nonneg hγ0 hx
  have h3 : 0 ≤ c * x := mul_nonneg hc hx
  by_cases hTx : T ≤ x
  · linarith [h hTx]
  · rw [abs_le]
    constructor <;> linarith

/-- For $n \ge 9$, $n + 1 \le n^{\log n}$. -/
private theorem add_one_le_rpow_log {n : ℝ} (hn : 9 ≤ n) : n + 1 ≤ n ^ Real.log n := by
  have hn0 : 0 < n := by linarith
  have hlog : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  calc n + 1 ≤ n ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    _ ≤ n ^ Real.log n := Real.rpow_le_rpow_of_exponent_le (by linarith) hlog

/-- For $9 \le n \le n'$, every $a \le (n + 1) n^{\log n}$ satisfies $a \le n'^{2 \log n'}$. -/
private theorem le_rpow_two_log_of_le {a n n' : ℝ} (hn : 9 ≤ n) (hnn' : n ≤ n')
    (ha : a ≤ (n + 1) * n ^ Real.log n) : a ≤ n' ^ (2 * Real.log n') := by
  have hn0 : 0 < n := by linarith
  have h1 := add_one_le_rpow_log hn
  have hp : 0 ≤ n ^ Real.log n := Real.rpow_nonneg hn0.le _
  have h2 : n ^ (2 * Real.log n) = n ^ Real.log n * n ^ Real.log n := by
    rw [two_mul, Real.rpow_add hn0]
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog' : Real.log n ≤ Real.log n' := Real.log_le_log hn0 hnn'
  have h3 : n ^ (2 * Real.log n) ≤ n' ^ (2 * Real.log n') :=
    calc n ^ (2 * Real.log n) ≤ n' ^ (2 * Real.log n) :=
          Real.rpow_le_rpow hn0.le hnn' (by positivity)
      _ ≤ n' ^ (2 * Real.log n') :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc a ≤ (n + 1) * n ^ Real.log n := ha
    _ ≤ n ^ Real.log n * n ^ Real.log n := mul_le_mul_of_nonneg_right h1 hp
    _ = n ^ (2 * Real.log n) := h2.symm
    _ ≤ n' ^ (2 * Real.log n') := h3

/-- In a linear hypergraph, at most $|B|$ edges contain a vertex $w \notin B$ and meet $B$. -/
private theorem card_filter_not_disjoint_le {W : Type} [DecidableEq W] {Hu : Finset (Finset W)}
    (hlin : IsLinear Hu) {w : W} {B : Finset W} (hw : w ∉ B) :
    (Hu.filter fun g => w ∈ g ∧ ¬Disjoint g B).card ≤ B.card := by
  have hsub : Hu.filter (fun g => w ∈ g ∧ ¬Disjoint g B) ⊆
      B.biUnion fun u => Hu.filter fun g => w ∈ g ∧ u ∈ g := by
    intro g hg
    rw [mem_filter] at hg
    obtain ⟨u, hug, huB⟩ := not_disjoint_iff.1 hg.2.2
    exact mem_biUnion.2 ⟨u, huB, mem_filter.2 ⟨hg.1, hg.2.1, hug⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ u ∈ B, (Hu.filter fun g => w ∈ g ∧ u ∈ g).card ≤ ∑ _u ∈ B, 1 := by
        refine sum_le_sum fun u hu => card_le_one.2 fun g hg g' hg' => ?_
        rw [mem_filter] at hg hg'
        by_contra hne
        have hwu : w ≠ u := fun h => hw (h ▸ hu)
        have h2 : ({w, u} : Finset W) ⊆ g ∩ g' := by
          intro x hx
          rw [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.2 ⟨hg.2.1, hg'.2.1⟩
          · exact mem_inter.2 ⟨hg.2.2, hg'.2.2⟩
        have h3 := card_le_card h2
        rw [card_pair hwu] at h3
        have h4 := hlin g hg.1 g' hg'.1 hne
        omega
    _ = B.card := by simp

/-! ### The uniform embedding -/

/-- **Embedding into a uniform linear hypergraph with all original degrees kept.** Let $V$ be a
finite set, $r \ge 2$ and $D_t \ge 1$ integers, and $(E_i)_{i \in s}$ a linear multi-hypergraph
on $V$: a family of subsets of $V$ indexed by a finite set $s$ with $|E_i \cap E_j| \le 1$ for
distinct $i, j \in s$. Assume $1 \le |E_i| \le r$ for $i \in s$ and $d(v) \le D_t$ for every
$v \in V$, where $d(v)$ is the number of $i \in s$ with $v \in E_i$. Then there are a finite set
$W$, an injective map $\iota : V \to W$, an $r$-uniform linear hypergraph $H_u$ on $W$ and sets
$t_i \subseteq W$, injective in $i \in s$, such that

* for $i \in s$, $t_i \in H_u$ and, for every $v \in V$, $\iota(v) \in t_i$ if and only if
  $v \in E_i$;
* every edge of $H_u$ containing a vertex $\iota(v)$ is $t_i$ for some $i \in s$;
* every vertex $w \in W$ has degree $d_{H_u}(w)$ (the number of edges of $H_u$ containing $w$)
  equal to $D_t$ or to $d(v)$ for some $v \in V$;
* $|W| \le (|V| + r|s|) \cdot r \cdot 2 \max(r, D_t)$.

This is a variant of Lemma 4.4 of Kang, Kelly, Kühn, Methuku and Osthus, derived here; it is
not of the paper's form (the paper bounds the degrees of the new vertices between $D - C$ and
$D$ and has a different size bound, while edges of $H_u$ through original vertices are images
of edges of $H$ here).

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Lemma 4.4. -/
theorem exists_nibble_embedding {V ι : Type} [Fintype V] [DecidableEq V]
    (E : ι → Finset V) (s : Finset ι) (hlin : IsLinearFam E s) {r : ℕ} (hr : 2 ≤ r)
    (hcard : ∀ i ∈ s, 1 ≤ (E i).card ∧ (E i).card ≤ r) {Dt : ℕ} (hDt : 1 ≤ Dt)
    (hdeg : ∀ v, mdegree E s v ≤ Dt) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (emb : V ↪ W) (Hu : Finset (Finset W))
      (tr : ι → Finset W),
      IsLinear Hu ∧ (∀ e ∈ Hu, e.card = r) ∧ Set.InjOn tr s ∧
      (∀ i ∈ s, tr i ∈ Hu ∧ ∀ v, emb v ∈ tr i ↔ v ∈ E i) ∧
      (∀ f ∈ Hu, ∀ v, emb v ∈ f → ∃ i ∈ s, tr i = f) ∧
      (∀ w, (∃ v, degree Hu w = mdegree E s v) ∨ degree Hu w = Dt) ∧
      Fintype.card W ≤ (Fintype.card V + r * s.card) * (r * (2 * max r Dt)) := by
  obtain ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hdegV, hdegW, hinj, htr, hrest, hcardW⟩ :=
    UniformEmbedding.exists_uniform_embedding_of_target r hr Dt hDt E s hlin hcard (mdegree E s)
      (fun v => le_rfl) hdeg
  have htr' : ∀ i ∈ s, tr i ∈ Hu ∧ ∀ v, emb v ∈ tr i ↔ v ∈ E i := by
    intro i hi
    refine ⟨(htr i hi).1, fun v => ?_⟩
    have h := (htr i hi).2
    rw [← h]
    simp [UErestrict]
  refine ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hinj, htr', ?_, ?_, hcardW⟩
  · intro f hf v hv
    have hsub : (s.filter fun i => v ∈ E i).image tr ⊆ Hu.filter fun e => emb v ∈ e := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := mem_image.1 he
      obtain ⟨his, hvi⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨(htr' i his).1, ((htr' i his).2 v).2 hvi⟩
    have hc : (Hu.filter fun e => emb v ∈ e).card ≤
        ((s.filter fun i => v ∈ E i).image tr).card := by
      rw [card_image_of_injOn (hinj.mono fun i hi => (mem_filter.1 hi).1)]
      exact (hdegV v).le
    have heq := eq_of_subset_of_card_le hsub hc
    have hfm : f ∈ (s.filter fun i => v ∈ E i).image tr := by
      rw [heq]
      exact mem_filter.2 ⟨hf, hv⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hfm
    exact ⟨i, (mem_filter.1 hi).1, rfl⟩
  · intro w
    rcases hdegW w with h | ⟨v, h⟩
    · exact Or.inr h
    · exact Or.inl ⟨v, h⟩

/-! ### The auxiliary hypergraph -/

section Aux

variable {W : Type} [DecidableEq W] {D : ℕ}

-- Vertices of the auxiliary hypergraph. The edges $f$ of $H_{\mathrm{unif}}$ (as `inl f`)
-- and $D$ copies $w^{(i)}$ of its vertices (as `inr (i, w)`).
abbrev AuxVert (W : Type) (D : ℕ) : Type := Finset W ⊕ (Fin D × W)

-- The $i$-th copy. The embedding $w \mapsto w^{(i)}$.
def auxCopy (i : Fin D) : W ↪ AuxVert W D :=
  ⟨fun w => Sum.inr (i, w), fun a b h => by simpa using h⟩

omit [DecidableEq W] in
/-- The $i$-th copy of $w$ is `inr (i, w)`. -/
@[simp] private theorem auxCopy_apply (i : Fin D) (w : W) : auxCopy i w = Sum.inr (i, w) :=
  rfl

-- Auxiliary edge. $\{f\} \cup f^{(i)}$, the edge $f$ of $H_{\mathrm{unif}}$ together with
-- the $i$-th copies of its vertices.
def auxEdge (f : Finset W) (i : Fin D) : Finset (AuxVert W D) :=
  insert (Sum.inl f) (f.map (auxCopy i))

/-- `inl g` lies in $\{f\} \cup f^{(i)}$ iff $g = f$. -/
private theorem inl_mem_auxEdge {f g : Finset W} {i : Fin D} :
    (Sum.inl g : AuxVert W D) ∈ auxEdge f i ↔ g = f := by
  unfold auxEdge
  rw [mem_insert, Finset.mem_map]
  constructor
  · rintro (h | ⟨a, -, h⟩)
    · exact Sum.inl.inj h
    · simp at h
  · rintro rfl
    exact Or.inl rfl

/-- $w^{(j)}$ lies in $\{f\} \cup f^{(i)}$ iff $j = i$ and $w \in f$. -/
private theorem inr_mem_auxEdge {f : Finset W} {i j : Fin D} {w : W} :
    (Sum.inr (j, w) : AuxVert W D) ∈ auxEdge f i ↔ j = i ∧ w ∈ f := by
  unfold auxEdge
  rw [mem_insert, Finset.mem_map]
  constructor
  · rintro (h | ⟨a, ha, h⟩)
    · simp at h
    · simp only [auxCopy_apply, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, ha⟩
  · rintro ⟨rfl, hw⟩
    exact Or.inr ⟨w, hw, rfl⟩

/-- Every vertex of $\{f\} \cup f^{(i)}$ is `inl f` or a copy $w^{(i)}$ with $w \in f$. -/
private theorem mem_auxEdge_cases {f : Finset W} {i : Fin D} {x : AuxVert W D}
    (hx : x ∈ auxEdge f i) :
    x = Sum.inl f ∨ ∃ w ∈ f, x = Sum.inr (i, w) := by
  rcases x with g | ⟨j, w⟩
  · exact Or.inl (by rw [inl_mem_auxEdge.1 hx])
  · obtain ⟨rfl, hw⟩ := inr_mem_auxEdge.1 hx
    exact Or.inr ⟨w, hw, rfl⟩

/-- $|\{f\} \cup f^{(i)}| = |f| + 1$. -/
private theorem card_auxEdge (f : Finset W) (i : Fin D) : (auxEdge f i).card = f.card + 1 := by
  unfold auxEdge
  rw [card_insert_of_notMem (by simp), card_map]

/-- For nonempty $f$, $\{f\} \cup f^{(i)} = \{g\} \cup g^{(j)}$ iff $f = g$ and $i = j$. -/
private theorem auxEdge_eq_iff {f g : Finset W} {i j : Fin D} (hf : f.Nonempty) :
    auxEdge f i = auxEdge g j ↔ f = g ∧ i = j := by
  constructor
  · intro h
    have h1 : (Sum.inl g : AuxVert W D) ∈ auxEdge f i := by
      rw [h]
      exact inl_mem_auxEdge.2 rfl
    have hgf := inl_mem_auxEdge.1 h1
    obtain ⟨w, hw⟩ := hf
    have h2 : (Sum.inr (i, w) : AuxVert W D) ∈ auxEdge g j := by
      rw [← h]
      exact inr_mem_auxEdge.2 ⟨rfl, hw⟩
    exact ⟨hgf.symm, (inr_mem_auxEdge.1 h2).1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Two distinct auxiliary edges share at most one vertex, provided distinct edges $f \ne g$
share at most one vertex. -/
private theorem card_inter_auxEdge_le_one {f g : Finset W} {i j : Fin D} (hne : (f, i) ≠ (g, j))
    (hfg : f ≠ g → (f ∩ g).card ≤ 1) : (auxEdge f i ∩ auxEdge g j).card ≤ 1 := by
  by_cases h : f = g
  · subst h
    have hij : i ≠ j := fun h' => hne (by rw [h'])
    have key : ∀ x, x ∈ auxEdge f i → x ∈ auxEdge f j → x = Sum.inl f := by
      intro x hx1 hx2
      rcases mem_auxEdge_cases hx1 with h1 | ⟨w, hw, rfl⟩
      · exact h1
      · exact absurd (inr_mem_auxEdge.1 hx2).1 hij
    apply card_le_one.2
    intro a ha b hb
    rw [mem_inter] at ha hb
    rw [key a ha.1 ha.2, key b hb.1 hb.2]
  · have hsub : auxEdge f i ∩ auxEdge g j ⊆ (f ∩ g).map (auxCopy i) := by
      intro x hx
      rw [mem_inter] at hx
      rcases mem_auxEdge_cases hx.1 with rfl | ⟨w, hw, rfl⟩
      · exact absurd (inl_mem_auxEdge.1 hx.2) h
      · obtain ⟨-, hwg⟩ := inr_mem_auxEdge.1 hx.2
        exact Finset.mem_map.2 ⟨w, mem_inter.2 ⟨hw, hwg⟩, rfl⟩
    exact (card_le_card hsub).trans (by rw [card_map]; exact hfg h)

variable [Fintype W] (Hu : Finset (Finset W)) (B : Fin D → Finset W)

-- Admissible pairs. The pairs $(f, i)$ with $f \in H_u$ and $f \cap B_i = \emptyset$.
def auxPairs : Finset (Finset W × Fin D) :=
  (Hu ×ˢ univ).filter fun p => Disjoint p.1 (B p.2)

-- Auxiliary hypergraph. The edges $\{f\} \cup f^{(i)}$ for $f \in H_u$ and colours $i$
-- with $f \cap B_i = \emptyset$.
def auxGraph : Finset (Finset (AuxVert W D)) :=
  (auxPairs Hu B).image fun p => auxEdge p.1 p.2

-- Vertices of the auxiliary hypergraph. The edges of $H_u$ and the copies $w^{(i)}$ with
-- $w \notin B_i$.
def auxSupport : Finset (AuxVert W D) :=
  Hu.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (univ.filter fun q : Fin D × W => q.2 ∉ B q.1).map ⟨Sum.inr, Sum.inr_injective⟩

variable {Hu B}

omit [Fintype W] in
/-- $(f, i)$ is admissible iff $f \in H_u$ and $f \cap B_i = \emptyset$. -/
private theorem mem_auxPairs {p : Finset W × Fin D} :
    p ∈ auxPairs Hu B ↔ p.1 ∈ Hu ∧ Disjoint p.1 (B p.2) := by
  simp [auxPairs]

omit [Fintype W] in
/-- The edges of the auxiliary hypergraph. -/
private theorem mem_auxGraph {e : Finset (AuxVert W D)} :
    e ∈ auxGraph Hu B ↔ ∃ f ∈ Hu, ∃ i, Disjoint f (B i) ∧ auxEdge f i = e := by
  simp only [auxGraph, mem_image, mem_auxPairs, Prod.exists]
  constructor
  · rintro ⟨f, i, ⟨hf, hd⟩, rfl⟩
    exact ⟨f, hf, i, hd, rfl⟩
  · rintro ⟨f, hf, i, hd, rfl⟩
    exact ⟨f, i, ⟨hf, hd⟩, rfl⟩

/-- `inl f` is a vertex of the auxiliary hypergraph iff $f \in H_u$. -/
private theorem inl_mem_auxSupport {f : Finset W} :
    (Sum.inl f : AuxVert W D) ∈ auxSupport Hu B ↔ f ∈ Hu := by
  simp [auxSupport]

/-- $w^{(i)}$ is a vertex of the auxiliary hypergraph iff $w \notin B_i$. -/
private theorem inr_mem_auxSupport {i : Fin D} {w : W} :
    (Sum.inr (i, w) : AuxVert W D) ∈ auxSupport Hu B ↔ w ∉ B i := by
  simp [auxSupport]

omit [Fintype W] in
/-- The auxiliary edges of admissible pairs are distinct when the edges of $H_u$ are
nonempty. -/
private theorem auxEdge_injOn (hne : ∀ f ∈ Hu, f.Nonempty) :
    Set.InjOn (fun p : Finset W × Fin D => auxEdge p.1 p.2) (auxPairs Hu B : Set _) := by
  rintro ⟨f, i⟩ hp ⟨g, j⟩ _ h
  have hf : f ∈ Hu := (mem_auxPairs.1 hp).1
  obtain ⟨rfl, rfl⟩ := (auxEdge_eq_iff (hne f hf)).1 h
  rfl

omit [Fintype W] in
/-- The auxiliary hypergraph of a linear hypergraph with nonempty edges is linear. -/
private theorem auxGraph_isLinear (hlin : IsLinear Hu) :
    IsLinear (auxGraph Hu B) := by
  intro e he e' he' hee'
  obtain ⟨f, hf, i, -, rfl⟩ := mem_auxGraph.1 he
  obtain ⟨g, hg, j, -, rfl⟩ := mem_auxGraph.1 he'
  refine card_inter_auxEdge_le_one ?_ fun hfg => hlin f hf g hg hfg
  intro h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact hee' rfl

omit [Fintype W] in
/-- The auxiliary hypergraph of an $r$-uniform hypergraph is $(r+1)$-uniform. -/
private theorem auxGraph_card {r : ℕ} (hr : ∀ f ∈ Hu, f.card = r) :
    ∀ e ∈ auxGraph Hu B, e.card = r + 1 := by
  intro e he
  obtain ⟨f, hf, i, -, rfl⟩ := mem_auxGraph.1 he
  rw [card_auxEdge, hr f hf]

/-- Every auxiliary edge consists of vertices of the auxiliary hypergraph. -/
private theorem auxGraph_subset_support {e : Finset (AuxVert W D)} (he : e ∈ auxGraph Hu B) :
    e ⊆ auxSupport Hu B := by
  obtain ⟨f, hf, i, hd, rfl⟩ := mem_auxGraph.1 he
  intro x hx
  rcases mem_auxEdge_cases hx with rfl | ⟨w, hw, rfl⟩
  · exact inl_mem_auxSupport.2 hf
  · exact inr_mem_auxSupport.2 (disjoint_left.1 hd hw)

omit [Fintype W] in
/-- The degree of a vertex $x$ of the auxiliary hypergraph is the number of admissible pairs
$(f, i)$ with $x \in \{f\} \cup f^{(i)}$. -/
private theorem degree_auxGraph (hne : ∀ f ∈ Hu, f.Nonempty) (x : AuxVert W D) :
    degree (auxGraph Hu B) x = ((auxPairs Hu B).filter fun p => x ∈ auxEdge p.1 p.2).card := by
  unfold degree auxGraph
  rw [filter_image, card_image_of_injOn]
  exact (auxEdge_injOn hne).mono (coe_subset.2 (filter_subset _ _))

omit [Fintype W] in
/-- The degree of `inl f` in the auxiliary hypergraph is the number of colours $i$ with
$f \cap B_i = \emptyset$. -/
private theorem degree_auxGraph_inl (hne : ∀ f ∈ Hu, f.Nonempty) {f : Finset W} (hf : f ∈ Hu) :
    degree (auxGraph Hu B) (Sum.inl f) = (univ.filter fun i => Disjoint f (B i)).card := by
  rw [degree_auxGraph hne]
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨-, hd⟩ := mem_auxPairs.1 hp1
    have h := inl_mem_auxEdge.1 hp2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [h]
    exact hd
  · intro p hp q hq h
    have h1 := inl_mem_auxEdge.1 (mem_filter.1 hp).2
    have h2 := inl_mem_auxEdge.1 (mem_filter.1 hq).2
    exact Prod.ext (h1.symm.trans h2) h
  · intro i hi
    exact ⟨(f, i), mem_filter.2 ⟨mem_auxPairs.2 ⟨hf, (mem_filter.1 hi).2⟩,
      inl_mem_auxEdge.2 rfl⟩, rfl⟩

omit [Fintype W] in
/-- The degree of $w^{(i)}$ in the auxiliary hypergraph is the number of edges $g \ni w$ of
$H_u$ with $g \cap B_i = \emptyset$. -/
private theorem degree_auxGraph_inr (hne : ∀ f ∈ Hu, f.Nonempty) (i : Fin D) (w : W) :
    degree (auxGraph Hu B) (Sum.inr (i, w)) =
      (Hu.filter fun g => w ∈ g ∧ Disjoint g (B i)).card := by
  rw [degree_auxGraph hne]
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨hpH, hd⟩ := mem_auxPairs.1 hp1
    obtain ⟨hi, hw⟩ := inr_mem_auxEdge.1 hp2
    refine mem_filter.2 ⟨hpH, hw, ?_⟩
    rw [hi]
    exact hd
  · intro p hp q hq h
    have h1 := (inr_mem_auxEdge.1 (mem_filter.1 hp).2).1
    have h2 := (inr_mem_auxEdge.1 (mem_filter.1 hq).2).1
    exact Prod.ext h (h1.symm.trans h2)
  · intro g hg
    obtain ⟨hgH, hw, hd⟩ := mem_filter.1 hg
    exact ⟨(g, i), mem_filter.2 ⟨mem_auxPairs.2 ⟨hgH, hd⟩, inr_mem_auxEdge.2 ⟨rfl, hw⟩⟩, rfl⟩

variable (B) in
/-- The number of copies $w^{(i)}$ with $w \notin B_i$ is $\sum_i (|W| - |B_i|)$. -/
private theorem card_filter_notMem_eq_sum :
    (univ.filter fun q : Fin D × W => q.2 ∉ B q.1).card =
      ∑ i, (Fintype.card W - (B i).card) := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  have h : (univ.filter fun w => w ∉ B i) = (B i)ᶜ := by
    ext w
    simp
  rw [h, card_compl]

/-- The number of vertices of the auxiliary hypergraph. -/
private theorem card_auxSupport :
    (auxSupport Hu B).card = Hu.card + ∑ i, (Fintype.card W - (B i).card) := by
  unfold auxSupport
  rw [card_union_of_disjoint, card_map, card_map, card_filter_notMem_eq_sum]
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨f, -, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨q, -, h⟩ := Finset.mem_map.1 hx'
  simp at h

end Aux

/-! ### Lemma 8.1 -/

/-- **The nibble lemma for fixed constants.** Let $r \ge 2$ be an integer and $\kappa, \gamma,
\beta$ reals with $0 < \gamma < 1$, $\beta > 0$, $18\beta \le \kappa$ and $\beta \le 1/18$. Let
$N_0$ and $n$ be integers such that the following instance of Corollary 4.3 holds: for every
$n' \ge N_0$, every set $X$ (with decidable equality), every finite $Y \subseteq X$ with
$|Y| = n'$, every $(r+1)$-uniform linear hypergraph $H$ on $X$ with all edges in $Y$, every real
$D_r \ge n'^{1/100}$ with $|d_H(v) - D_r| \le 2\beta D_r$ for all $v \in Y$, and every family
$\mathcal F$ of subsets of $Y$ with $|\mathcal F| \le n'^{2 \log n'}$, there is a matching
$M \subseteq H$ with $\bigl||S \setminus V(M)| - \gamma |S|\bigr| \le 8\beta |S|$ for every
$S \in \mathcal F$ with $|S| \ge D_r^{1/20}$. Assume also $n \ge N_0$, $n \ge 9$,
$n \ge 36 r^2$ and $n^{1/20} \le \kappa n/2$, and let $D$ be an integer with
$n^{1/2} \le D \le n$, $D \ge 2$ and $D^{1/20} \le \kappa D/2$.

Let $(E_i)_{i \in s}$ be a linear multi-hypergraph on a set $V$ of $n$ vertices (a family of
subsets of $V$ indexed by a finite set $s$ with $|E_i \cap E_j| \le 1$ for distinct
$i, j \in s$), and $s' \subseteq s$ with $|E_i| \le r$ for $i \in s'$ and
$|d_{s'}(w) - D| \le \beta D$ for every $w \in V$, where $d_{s'}(w)$ is the number of
$i \in s'$ with $w \in E_i$. Let $\mathcal F_V$ be a family of subsets of $V$ and
$\mathcal F_E$ a family of subsets of $s'$, with $|\mathcal F_V|, |\mathcal F_E| \le
n^{\log n}$. Let $M_1, \dots, M_D \subseteq s \setminus s'$ be pairwise disjoint matchings
(each a set of indices whose edges are pairwise disjoint) with $|V(M_i)| \le \beta D$, where
$V(M) = \bigcup_{j \in M} E_j$, such that every $E_e$, $e \in s'$, meets $V(M_i)$ for at most
$\beta D$ indices $i$. Then there are pairwise disjoint matchings $N_1, \dots, N_D \subseteq s$
with $M_i \subseteq N_i$ and $N_i \setminus M_i \subseteq s'$, such that
$\bigl||F \setminus V(N_i)| - \gamma |F|\bigr| \le \kappa n$ for every $i$ and every
$F \in \mathcal F_V$, and
$$\Bigl|F \setminus \bigcup_j N_j\Bigr| \le \gamma |F| + \kappa \max(|F|, D)
\quad \text{for every } F \in \mathcal F_E.$$
Here $\log$ is the natural logarithm. This deterministic core of Lemma 8.1 is derived here.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Lemma 8.1. -/
theorem nibble_core {r : ℕ} (hr : 2 ≤ r) {κ γ β : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβκ : 18 * β ≤ κ) (hβ1 : β ≤ 1 / 18) {N0 n : ℕ}
    (hcor : ∀ n' ≥ N0, ∀ (X : Type) [DecidableEq X] (Y : Finset X), Y.card = n' →
      ∀ (H : Finset (Finset X)) (Dr : ℝ), IsLinear H → (∀ e ∈ H, e.card = r + 1) →
        (∀ e ∈ H, e ⊆ Y) → (n' : ℝ) ^ (1 / 100 : ℝ) ≤ Dr →
        (∀ v ∈ Y, |(degree H v : ℝ) - Dr| ≤ 2 * β * Dr) →
      ∀ F : Finset (Finset X), (F.card : ℝ) ≤ (n' : ℝ) ^ (2 * Real.log n') →
        (∀ S ∈ F, S ⊆ Y) →
      ∃ M ⊆ H, (M : Set (Finset X)).PairwiseDisjoint id ∧
        ∀ S ∈ F, Dr ^ (1 / 20 : ℝ) ≤ (S.card : ℝ) →
          |((S \ M.biUnion id).card : ℝ) - γ * S.card| ≤ 4 * (2 * β) * S.card)
    (hnN0 : N0 ≤ n) (hn9 : 9 ≤ n) (hnr : 36 * r ^ 2 ≤ n)
    (hn20 : (n : ℝ) ^ (1 / 20 : ℝ) ≤ κ / 2 * n)
    {D : ℕ} (hD1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ D) (hD2 : D ≤ n) (hD3 : 2 ≤ D)
    (hD20 : (D : ℝ) ^ (1 / 20 : ℝ) ≤ κ / 2 * D)
    {V : Type} [Fintype V] [DecidableEq V] (hV : Fintype.card V = n)
    {ι : Type} [DecidableEq ι] (E : ι → Finset V) (s s' : Finset ι) (hlin : IsLinearFam E s)
    (hs' : s' ⊆ s) (hcard : ∀ i ∈ s', (E i).card ≤ r)
    (hdeg : ∀ w, |(mdegree E s' w : ℝ) - D| ≤ β * D)
    (FV : Finset (Finset V)) (FE : Finset (Finset ι)) (hFE : ∀ F ∈ FE, F ⊆ s')
    (hFV : (FV.card : ℝ) ≤ (n : ℝ) ^ Real.log n) (hFEc : (FE.card : ℝ) ≤ (n : ℝ) ^ Real.log n)
    (M : Fin D → Finset ι) (hM : IsMatchingSystem E (s \ s') M)
    (hMc : ∀ i, ((covered E (M i)).card : ℝ) ≤ β * D)
    (hMe : ∀ e ∈ s', ((univ.filter fun i => (E e ∩ covered E (M i)).Nonempty).card : ℝ) ≤
      β * D) :
    ∃ N : Fin D → Finset ι, IsMatchingSystem E s N ∧
      (∀ i, M i ⊆ N i ∧ N i \ M i ⊆ s') ∧ (∀ i, IsPseudorandom E (N i) FV γ κ) ∧
      ∀ F ∈ FE, ((F \ univ.biUnion N).card : ℝ) ≤ γ * F.card + κ * max (F.card : ℝ) D := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hDn : (D : ℝ) ≤ n := by exact_mod_cast hD2
  have hD2r : (2 : ℝ) ≤ D := by exact_mod_cast hD3
  have hβD : 0 ≤ β * D := by positivity
  -- the empty edges and the other edges of `H'`
  set s₀ := s'.filter fun j => E j = ∅ with hs₀
  set s'' := s'.filter fun j => (E j).Nonempty with hs''
  have hs''s' : s'' ⊆ s' := filter_subset _ _
  have hmdeg : ∀ v, mdegree E s'' v = mdegree E s' v := by
    intro v
    unfold mdegree
    congr 1
    ext j
    simp only [hs'', mem_filter]
    constructor
    · rintro ⟨⟨hj, -⟩, hv⟩
      exact ⟨hj, hv⟩
    · rintro ⟨hj, hv⟩
      exact ⟨⟨hj, ⟨v, hv⟩⟩, hv⟩
  have hdlo : ∀ v, (1 - β) * D ≤ (mdegree E s'' v : ℝ) := fun v => by
    have := (abs_le.1 (hdeg v)).1
    rw [hmdeg]
    linarith
  have hdhi : ∀ v, (mdegree E s'' v : ℝ) ≤ (1 + β) * D := fun v => by
    have := (abs_le.1 (hdeg v)).2
    rw [hmdeg]
    linarith
  set Dt := ⌊(1 + β) * D⌋₊ with hDt
  have hDtle : (Dt : ℝ) ≤ (1 + β) * D := Nat.floor_le (by positivity)
  have hτD : ∀ v, mdegree E s'' v ≤ Dt := fun v => Nat.le_floor (hdhi v)
  obtain ⟨v0⟩ : Nonempty V := by
    rw [← Fintype.card_pos_iff, hV]
    omega
  have hDt1 : 1 ≤ Dt := by
    have h1 : (1 : ℝ) ≤ (1 - β) * D := by nlinarith
    have h2 : 1 ≤ mdegree E s'' v0 := by exact_mod_cast h1.trans (hdlo v0)
    exact h2.trans (hτD v0)
  have hDt2n : Dt ≤ 2 * n := by
    have : (Dt : ℝ) ≤ 2 * n := by nlinarith
    exact_mod_cast this
  -- the uniform embedding
  have hlin'' : IsLinearFam E s'' := hlin.mono (hs''s'.trans hs')
  have hcard'' : ∀ i ∈ s'', 1 ≤ (E i).card ∧ (E i).card ≤ r := fun i hi => by
    obtain ⟨hi', hne⟩ := mem_filter.1 hi
    exact ⟨card_pos.2 hne, hcard i hi'⟩
  obtain ⟨W, _, _, emb, Hu, tr, hHulin, hHuunif, htrinj, htr, hkey, hHudeg, hWcard⟩ :=
    exists_nibble_embedding E s'' hlin'' hr hcard'' hDt1 hτD
  have hHune : ∀ f ∈ Hu, f.Nonempty := fun f hf =>
    card_pos.1 (by rw [hHuunif f hf]; omega)
  have hHudeg' : ∀ w, (1 - β) * D ≤ (degree Hu w : ℝ) ∧ (degree Hu w : ℝ) ≤ (1 + β) * D := by
    intro w
    rcases hHudeg w with ⟨v, hv⟩ | hv
    · rw [hv]
      exact ⟨hdlo v, hdhi v⟩
    · rw [hv]
      exact ⟨(hdlo v0).trans (by exact_mod_cast hτD v0), hDtle⟩
  have hHuDt : ∀ w, degree Hu w ≤ Dt := fun w => Nat.le_floor (hHudeg' w).2
  set B : Fin D → Finset W := fun i => (covered E (M i)).map emb with hB
  have hBcard : ∀ i, ((B i).card : ℝ) ≤ β * D := fun i => by
    simp only [hB, card_map]
    exact hMc i
  -- the auxiliary hypergraph
  set Haux := auxGraph Hu B with hHaux
  set Y := auxSupport Hu B with hY
  set n' := Y.card with hn'
  have hlinAux : IsLinear Haux := auxGraph_isLinear hHulin
  have hunifAux : ∀ e ∈ Haux, e.card = r + 1 := auxGraph_card hHuunif
  have hsubAux : ∀ e ∈ Haux, e ⊆ Y := fun e he => auxGraph_subset_support he
  have hWn : n ≤ Fintype.card W := hV ▸ Fintype.card_le_of_embedding emb
  have hn'eq : n' = Hu.card + ∑ i, (Fintype.card W - (B i).card) := card_auxSupport
  have hn'lo : n ≤ n' := by
    have hBn : ∀ i, 2 * (B i).card ≤ n := fun i => by
      have h := hBcard i
      have : (2 * (B i).card : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    let i0 : Fin D := ⟨0, by omega⟩
    let i1 : Fin D := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsum := Finset.sum_le_sum_of_subset (f := fun i => Fintype.card W - (B i).card)
      (subset_univ {i0, i1})
    rw [sum_pair hi01] at hsum
    have := hBn i0
    have := hBn i1
    omega
  have hs''card : s''.card ≤ n * Dt := by
    have := UniformEmbedding.card_le_card_mul_of_mdegree_le E s'' (fun i hi => (hcard'' i hi).1) hτD
    rwa [hV] at this
  have hrn : r ≤ n := by nlinarith
  have hW : Fintype.card W ≤ 12 * r ^ 2 * n ^ 3 := by
    rw [hV] at hWcard
    have hmax : max r Dt ≤ 2 * n := max_le (by omega) hDt2n
    have h1 : 1 ≤ r := by omega
    have h2 : 1 ≤ n := by omega
    calc Fintype.card W ≤ (n + r * s''.card) * (r * (2 * max r Dt)) := hWcard
      _ ≤ (n + r * (n * (2 * n))) * (r * (2 * (2 * n))) := by
          gcongr
          exact hs''card.trans (Nat.mul_le_mul_left _ hDt2n)
      _ = 4 * r * n ^ 2 + 8 * r ^ 2 * n ^ 3 := by ring
      _ ≤ 4 * r ^ 2 * n ^ 3 + 8 * r ^ 2 * n ^ 3 := by
          have h3 : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
          have h4 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right h2 (by norm_num)
          have : 4 * r * n ^ 2 ≤ 4 * r ^ 2 * n ^ 3 := by gcongr
          omega
      _ = 12 * r ^ 2 * n ^ 3 := by ring
  have hHucard : Hu.card ≤ Fintype.card W * Dt :=
    UniformEmbedding.card_le_card_mul_of_mdegree_le id Hu (fun f hf => card_pos.2 (hHune f hf))
      (fun w => (show degree Hu w ≤ Dt from hHuDt w))
  have hsumW : ∑ i, (Fintype.card W - (B i).card) ≤ D * Fintype.card W := by
    calc ∑ i, (Fintype.card W - (B i).card) ≤ ∑ _i : Fin D, Fintype.card W :=
          sum_le_sum fun i _ => Nat.sub_le _ _
      _ = D * Fintype.card W := by simp
  have hn'hi : n' ≤ n ^ 5 := by
    rw [hn'eq]
    calc Hu.card + ∑ i, (Fintype.card W - (B i).card)
        ≤ Fintype.card W * (2 * n) + n * Fintype.card W :=
          add_le_add (hHucard.trans (Nat.mul_le_mul_left _ hDt2n))
            (hsumW.trans (Nat.mul_le_mul_right _ hD2))
      _ = 3 * n * Fintype.card W := by ring
      _ ≤ 3 * n * (12 * r ^ 2 * n ^ 3) := by gcongr
      _ = 36 * r ^ 2 * n ^ 4 := by ring
      _ ≤ n * n ^ 4 := by gcongr
      _ = n ^ 5 := by ring
  have hD' : (n' : ℝ) ^ (1 / 100 : ℝ) ≤ D := by
    calc (n' : ℝ) ^ (1 / 100 : ℝ) ≤ ((n : ℝ) ^ 5) ^ (1 / 100 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn'hi) (by norm_num)
      _ = (n : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
          norm_num
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      _ ≤ D := hD1
  -- degrees of the auxiliary hypergraph
  have hdegAux : ∀ x ∈ Y, |(degree Haux x : ℝ) - D| ≤ 2 * β * D := by
    intro x hx
    rcases x with f | ⟨i, w⟩
    · have hf : f ∈ Hu := inl_mem_auxSupport.1 hx
      rw [degree_auxGraph_inl hHune hf]
      have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin D)))
        (fun i => Disjoint f (B i))
      rw [card_univ, Fintype.card_fin] at hsplit
      have hbad : ((univ.filter fun i => ¬Disjoint f (B i)).card : ℝ) ≤ β * D := by
        by_cases hemb : ∃ v, emb v ∈ f
        · obtain ⟨v, hv⟩ := hemb
          obtain ⟨j, hj, rfl⟩ := hkey f hf v hv
          have heq : (univ.filter fun i => ¬Disjoint (tr j) (B i)) =
              univ.filter fun i => (E j ∩ covered E (M i)).Nonempty := by
            ext i
            simp only [mem_filter, mem_univ, true_and, not_disjoint_iff, hB, Finset.mem_map]
            constructor
            · rintro ⟨a, ha, v', hv', rfl⟩
              exact ⟨v', mem_inter.2 ⟨((htr j hj).2 v').1 ha, hv'⟩⟩
            · rintro ⟨v', hv'⟩
              obtain ⟨h1, h2⟩ := mem_inter.1 hv'
              exact ⟨emb v', ((htr j hj).2 v').2 h1, v', h2, rfl⟩
          rw [heq]
          exact hMe j (hs''s' hj)
        · simp only [not_exists] at hemb
          have h0 : (univ.filter fun i => ¬Disjoint f (B i)) = ∅ := by
            ext i
            simp only [mem_filter, mem_univ, true_and, not_disjoint_iff, hB, Finset.mem_map]
            simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
            intro a ha v' _ hva
            rw [← hva] at ha
            exact hemb v' ha
          rw [h0, card_empty, Nat.cast_zero]
          exact hβD
      have hsum : ((univ.filter fun i => Disjoint f (B i)).card : ℝ) +
          ((univ.filter fun i => ¬Disjoint f (B i)).card : ℝ) = D := by
        exact_mod_cast hsplit
      have hnn : (0 : ℝ) ≤ ((univ.filter fun i => ¬Disjoint f (B i)).card : ℝ) :=
        Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    · have hw : w ∉ B i := inr_mem_auxSupport.1 hx
      rw [degree_auxGraph_inr hHune]
      have hsplit : degree Hu w = (Hu.filter fun g => w ∈ g ∧ Disjoint g (B i)).card +
          (Hu.filter fun g => w ∈ g ∧ ¬Disjoint g (B i)).card := by
        unfold degree
        rw [← filter_filter, ← filter_filter]
        exact (card_filter_add_card_filter_not _).symm
      have hbad := card_filter_not_disjoint_le hHulin hw
      have h1 := hHudeg' w
      have h2 : (degree Hu w : ℝ) = ((Hu.filter fun g => w ∈ g ∧ Disjoint g (B i)).card : ℝ) +
          ((Hu.filter fun g => w ∈ g ∧ ¬Disjoint g (B i)).card : ℝ) := by
        exact_mod_cast hsplit
      have h3 : ((Hu.filter fun g => w ∈ g ∧ ¬Disjoint g (B i)).card : ℝ) ≤ β * D :=
        (by exact_mod_cast hbad : (_ : ℝ) ≤ _).trans (hBcard i)
      have h4 : (0 : ℝ) ≤ ((Hu.filter fun g => w ∈ g ∧ ¬Disjoint g (B i)).card : ℝ) :=
        Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
  -- the test sets
  set FA : Finset (Finset (AuxVert W D)) := (FV ×ˢ (univ : Finset (Fin D))).image
    fun p => (p.1 \ covered E (M p.2)).map (emb.trans (auxCopy p.2)) with hFA
  set FB : Finset (Finset (AuxVert W D)) := FE.image
    fun F => (F ∩ s'').image fun j => (Sum.inl (tr j) : AuxVert W D) with hFB
  set Faux := FA ∪ FB with hFaux
  have hFauxcard : (Faux.card : ℝ) ≤ (n' : ℝ) ^ (2 * Real.log n') := by
    have h1 : Faux.card ≤ FV.card * D + FE.card := by
      calc Faux.card ≤ FA.card + FB.card := card_union_le _ _
        _ ≤ (FV ×ˢ (univ : Finset (Fin D))).card + FE.card :=
            add_le_add card_image_le card_image_le
        _ = FV.card * D + FE.card := by simp [card_product]
    have h2 : (Faux.card : ℝ) ≤ FV.card * D + FE.card := by exact_mod_cast h1
    have hP : 0 ≤ (n : ℝ) ^ Real.log n := Real.rpow_nonneg hn0.le _
    apply le_rpow_two_log_of_le (n := n) (by exact_mod_cast hn9) (by exact_mod_cast hn'lo)
    calc (Faux.card : ℝ) ≤ FV.card * D + FE.card := h2
      _ ≤ (n : ℝ) ^ Real.log n * n + (n : ℝ) ^ Real.log n :=
          add_le_add (mul_le_mul hFV hDn (Nat.cast_nonneg _) hP) hFEc
      _ = (n + 1) * (n : ℝ) ^ Real.log n := by ring
  have hFauxsub : ∀ S ∈ Faux, S ⊆ Y := by
    intro S hS
    rcases mem_union.1 hS with hS | hS
    · obtain ⟨⟨A, i⟩, -, rfl⟩ := mem_image.1 hS
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      change (Sum.inr (i, emb a) : AuxVert W D) ∈ Y
      refine inr_mem_auxSupport.2 fun h => ?_
      have : a ∈ covered E (M i) := (Finset.mem_map' emb).1 h
      exact (Finset.mem_sdiff.1 ha).2 this
    · obtain ⟨F, -, rfl⟩ := mem_image.1 hS
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      exact inl_mem_auxSupport.2 (htr j (mem_inter.1 hj).2).1
  -- the pseudorandom matching of the auxiliary hypergraph
  obtain ⟨Nst, hNstH, hNstD, hNst⟩ := hcor n' (hnN0.trans hn'lo) (AuxVert W D) Y rfl Haux D
    hlinAux hunifAux hsubAux hD' hdegAux Faux hFauxcard hFauxsub
  have hNstEdge : ∀ e ∈ Nst, ∃ f ∈ Hu, ∃ i, Disjoint f (B i) ∧ auxEdge f i = e :=
    fun e he => mem_auxGraph.1 (hNstH he)
  -- decoding
  set N' : Fin D → Finset ι := fun i => s''.filter fun j => auxEdge (tr j) i ∈ Nst with hN'
  have hmemN' : ∀ i j, j ∈ N' i ↔ j ∈ s'' ∧ auxEdge (tr j) i ∈ Nst := fun i j => by
    simp [hN']
  have hdisjB : ∀ i j, j ∈ N' i → Disjoint (tr j) (B i) := by
    intro i j hj
    obtain ⟨hjs, hjN⟩ := (hmemN' i j).1 hj
    obtain ⟨f, hf, i', hd, he⟩ := hNstEdge _ hjN
    obtain ⟨rfl, rfl⟩ := (auxEdge_eq_iff (hHune f hf)).1 he
    exact hd
  have hcovM : ∀ i j, j ∈ N' i → ∀ v ∈ E j, v ∉ covered E (M i) := by
    intro i j hj v hv hvM
    have hj'' := ((hmemN' i j).1 hj).1
    exact disjoint_left.1 (hdisjB i j hj) (((htr j hj'').2 v).2 hv)
      (Finset.mem_map_of_mem emb hvM)
  have hpairN' : ∀ i j j', j ∈ N' i → j' ∈ N' i → j ≠ j' → Disjoint (E j) (E j') := by
    intro i j j' hj hj' hne
    obtain ⟨hjs, hjN⟩ := (hmemN' i j).1 hj
    obtain ⟨hjs', hjN'⟩ := (hmemN' i j').1 hj'
    rw [disjoint_left]
    intro v hv hv'
    have hne' : auxEdge (tr j) i ≠ auxEdge (tr j') i := by
      intro h
      exact hne (htrinj (mem_coe.2 hjs) (mem_coe.2 hjs')
        ((auxEdge_eq_iff (hHune _ (htr j hjs).1)).1 h).1)
    have hd : Disjoint (auxEdge (tr j) i) (auxEdge (tr j') i) :=
      hNstD (mem_coe.2 hjN) (mem_coe.2 hjN') hne'
    exact disjoint_left.1 hd (inr_mem_auxEdge.2 ⟨rfl, ((htr j hjs).2 v).2 hv⟩)
      (inr_mem_auxEdge.2 ⟨rfl, ((htr j' hjs').2 v).2 hv'⟩)
  have hdisjN'' : ∀ i i' j, i ≠ i' → j ∈ N' i → j ∉ N' i' := by
    intro i i' j hii' hj hj'
    obtain ⟨hjs, hjN⟩ := (hmemN' i j).1 hj
    obtain ⟨-, hjN'⟩ := (hmemN' i' j).1 hj'
    have hne' : auxEdge (tr j) i ≠ auxEdge (tr j) i' := fun h =>
      hii' ((auxEdge_eq_iff (hHune _ (htr j hjs).1)).1 h).2
    exact disjoint_left.1 (hNstD (mem_coe.2 hjN) (mem_coe.2 hjN') hne')
      (inl_mem_auxEdge.2 rfl) (inl_mem_auxEdge.2 rfl)
  have hcovN' : ∀ i v, v ∈ covered E (N' i) ↔ (Sum.inr (i, emb v) : AuxVert W D) ∈
      Nst.biUnion id := by
    intro i v
    rw [mem_covered, mem_biUnion]
    constructor
    · rintro ⟨j, hj, hv⟩
      obtain ⟨hjs, hjN⟩ := (hmemN' i j).1 hj
      exact ⟨_, hjN, inr_mem_auxEdge.2 ⟨rfl, ((htr j hjs).2 v).2 hv⟩⟩
    · rintro ⟨e, he, hx⟩
      obtain ⟨f, hf, i', -, rfl⟩ := hNstEdge e he
      obtain ⟨rfl, hvf⟩ := inr_mem_auxEdge.1 hx
      obtain ⟨j, hj, rfl⟩ := hkey f hf v hvf
      exact ⟨j, (hmemN' i j).2 ⟨hj, he⟩, ((htr j hj).2 v).1 hvf⟩
  have hinlN : ∀ j ∈ s'', (Sum.inl (tr j) : AuxVert W D) ∈ Nst.biUnion id → ∃ i, j ∈ N' i := by
    intro j hj hx
    obtain ⟨e, he, hx⟩ := mem_biUnion.1 hx
    obtain ⟨f, hf, i', -, rfl⟩ := hNstEdge e he
    have h := inl_mem_auxEdge.1 hx
    subst h
    exact ⟨i', (hmemN' i' j).2 ⟨hj, he⟩⟩
  -- the matchings
  set i0 : Fin D := ⟨0, by omega⟩ with hi0
  set N : Fin D → Finset ι := fun i => M i ∪ N' i ∪ (if i = i0 then s₀ else ∅) with hNdef
  have hmemN : ∀ i j, j ∈ N i ↔ j ∈ M i ∨ j ∈ N' i ∨ (i = i0 ∧ j ∈ s₀) := by
    intro i j
    simp only [hNdef, mem_union]
    split_ifs with h <;> simp [h, or_assoc]
  have hempty : ∀ j, j ∈ s₀ → E j = ∅ := fun j hj => (mem_filter.1 hj).2
  have hNsub : ∀ i, N i ⊆ s := by
    intro i j hj
    rcases (hmemN i j).1 hj with h | h | ⟨-, h⟩
    · exact (Finset.mem_sdiff.1 ((hM.1 i).1 h)).1
    · exact hs' (hs''s' ((hmemN' i j).1 h).1)
    · exact hs' (filter_subset _ _ h)
  have hNmatch : ∀ i, IsMatchingFam E (N i) := by
    intro i a ha b hb hab
    change Disjoint (E a) (E b)
    rcases (hmemN i a).1 ha with ha' | ha' | ⟨-, ha'⟩
    · rcases (hmemN i b).1 hb with hb' | hb' | ⟨-, hb'⟩
      · exact (hM.1 i).2 ha' hb' hab
      · rw [disjoint_left]
        intro v hva hvb
        exact hcovM i b hb' v hvb (mem_covered.2 ⟨a, ha', hva⟩)
      · rw [hempty b hb']
        exact disjoint_empty_right _
    · rcases (hmemN i b).1 hb with hb' | hb' | ⟨-, hb'⟩
      · rw [disjoint_left]
        intro v hva hvb
        exact hcovM i a ha' v hva (mem_covered.2 ⟨b, hb', hvb⟩)
      · exact hpairN' i a b ha' hb' hab
      · rw [hempty b hb']
        exact disjoint_empty_right _
    · rw [hempty a ha']
      exact disjoint_empty_left _
  have hNdisj : Pairwise fun i i' => Disjoint (N i) (N i') := by
    intro i i' hii'
    rw [disjoint_left]
    intro j hj hj'
    have hns : ∀ k, j ∈ M k → j ∉ s' := fun k h => (Finset.mem_sdiff.1 ((hM.1 k).1 h)).2
    have hN's : ∀ k, j ∈ N' k → j ∈ s' := fun k h => hs''s' ((hmemN' k j).1 h).1
    have hs₀s : j ∈ s₀ → j ∈ s' := fun h => filter_subset _ _ h
    have hs₀s'' : j ∈ s₀ → ∀ k, j ∉ N' k := fun h k h' => by
      have h1 := (mem_filter.1 ((hmemN' k j).1 h').1).2
      rw [hempty j h] at h1
      exact not_nonempty_empty h1
    rcases (hmemN i j).1 hj with h1 | h1 | ⟨hi, h1⟩ <;>
      rcases (hmemN i' j).1 hj' with h2 | h2 | ⟨hi', h2⟩
    · exact disjoint_left.1 (hM.2 hii') h1 h2
    · exact hns i h1 (hN's i' h2)
    · exact hns i h1 (hs₀s h2)
    · exact hns i' h2 (hN's i h1)
    · exact hdisjN'' i i' j hii' h1 h2
    · exact hs₀s'' h2 i h1
    · exact hns i' h2 (hs₀s h1)
    · exact hs₀s'' h1 i' h2
    · exact hii' (hi.trans hi'.symm)
  have hcovNi : ∀ i, covered E (N i) = covered E (M i) ∪ covered E (N' i) := by
    intro i
    ext v
    simp only [mem_covered, mem_union]
    constructor
    · rintro ⟨j, hj, hv⟩
      rcases (hmemN i j).1 hj with h | h | ⟨-, h⟩
      · exact Or.inl ⟨j, h, hv⟩
      · exact Or.inr ⟨j, h, hv⟩
      · rw [hempty j h] at hv
        simp at hv
    · rintro (⟨j, hj, hv⟩ | ⟨j, hj, hv⟩)
      · exact ⟨j, (hmemN i j).2 (Or.inl hj), hv⟩
      · exact ⟨j, (hmemN i j).2 (Or.inr (Or.inl hj)), hv⟩
  -- pseudorandomness (8.1.2)
  have hpr : ∀ i, IsPseudorandom E (N i) FV γ κ := by
    intro i S hS
    set X := S \ covered E (M i) with hX
    have hXS : S \ covered E (N i) = X \ covered E (N' i) := by
      rw [hcovNi, hX]
      ext v
      simp only [Finset.mem_sdiff, mem_union]
      tauto
    have hmapeq : (X \ covered E (N' i)).map (emb.trans (auxCopy i)) =
        X.map (emb.trans (auxCopy i)) \ Nst.biUnion id := by
      ext y
      simp only [Finset.mem_map, Finset.mem_sdiff, Function.Embedding.trans_apply, auxCopy_apply]
      constructor
      · rintro ⟨a, ⟨haX, haN⟩, rfl⟩
        exact ⟨⟨a, haX, rfl⟩, fun h => haN ((hcovN' i a).2 h)⟩
      · rintro ⟨⟨a, haX, rfl⟩, hy⟩
        exact ⟨a, ⟨haX, fun h => hy ((hcovN' i a).1 h)⟩, rfl⟩
    have hXmem : X.map (emb.trans (auxCopy i)) ∈ Faux :=
      mem_union_left _ (mem_image.2 ⟨(S, i), mem_product.2 ⟨hS, mem_univ _⟩, rfl⟩)
    have hcardX : (X.map (emb.trans (auxCopy i))).card = X.card := card_map _
    have hb := hNst _ hXmem
    rw [hcardX] at hb
    have ha_eq : ((S \ covered E (N i)).card : ℝ) =
        ((X.map (emb.trans (auxCopy i)) \ Nst.biUnion id).card : ℝ) := by
      rw [hXS, ← hmapeq, card_map]
    have hax : ((X.map (emb.trans (auxCopy i)) \ Nst.biUnion id).card : ℝ) ≤ X.card := by
      rw [← hcardX]
      exact_mod_cast card_le_card sdiff_subset
    have hmain := abs_sub_le_of_large (Nat.cast_nonneg _) hax hγ0.le hγ1.le
      (by positivity : (0 : ℝ) ≤ 4 * (2 * β)) (Real.rpow_nonneg (Nat.cast_nonneg D) _) hb
    have hSX : (S.card : ℝ) ≤ X.card + β * D := by
      have h1 : S.card ≤ X.card + (covered E (M i)).card := by
        rw [hX]
        exact card_le_card_sdiff_add_card
      have h2 : (S.card : ℝ) ≤ X.card + (covered E (M i)).card := by exact_mod_cast h1
      linarith [hMc i]
    have hXS' : (X.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card sdiff_subset
    have hXn : (X.card : ℝ) ≤ n := by
      rw [← hV]
      exact_mod_cast card_le_univ X
    have hD20n : (D : ℝ) ^ (1 / 20 : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hDn (by norm_num)
    have hβX : β * X.card ≤ β * n := mul_le_mul_of_nonneg_left hXn hβ0.le
    have hγSX : γ * ((S.card : ℝ) - X.card) ≤ (S.card : ℝ) - X.card :=
      mul_le_of_le_one_left (sub_nonneg.2 hXS') hγ1.le
    have hβDn : β * D ≤ β * n := mul_le_mul_of_nonneg_left hDn hβ0.le
    have hγx : γ * X.card ≤ γ * S.card := mul_le_mul_of_nonneg_left hXS' hγ0.le
    have hκn : 18 * β * n ≤ κ * n := mul_le_mul_of_nonneg_right hβκ hn0.le
    rw [ha_eq, hV]
    rw [abs_le] at hmain ⊢
    obtain ⟨hm1, hm2⟩ := hmain
    constructor <;> linarith
  -- (8.1.3)
  have hfe : ∀ F ∈ FE, ((F \ univ.biUnion N).card : ℝ) ≤ γ * F.card + κ * max (F.card : ℝ) D := by
    intro F hF
    set G := (F ∩ s'').image fun j => (Sum.inl (tr j) : AuxVert W D) with hG
    have hinj : Set.InjOn (fun j => (Sum.inl (tr j) : AuxVert W D)) (s'' : Set ι) :=
      fun j hj j' hj' h => htrinj hj hj' (Sum.inl.inj h)
    have hGcard : G.card = (F ∩ s'').card :=
      card_image_of_injOn (hinj.mono (coe_subset.2 inter_subset_right))
    have h1 : F \ univ.biUnion N ⊆ (F ∩ s'') \ univ.biUnion N' := by
      intro j hj
      obtain ⟨hjF, hjN⟩ := Finset.mem_sdiff.1 hj
      have hjs' := hFE F hF hjF
      have hne : (E j).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        exact hjN (mem_biUnion.2 ⟨i0, mem_univ _,
          (hmemN i0 j).2 (Or.inr (Or.inr ⟨rfl, mem_filter.2 ⟨hjs', hemp⟩⟩))⟩)
      refine Finset.mem_sdiff.2 ⟨mem_inter.2 ⟨hjF, mem_filter.2 ⟨hjs', hne⟩⟩, fun h => hjN ?_⟩
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 h
      exact mem_biUnion.2 ⟨i, mem_univ _, (hmemN i j).2 (Or.inr (Or.inl hi))⟩
    have h2 : ((F ∩ s'') \ univ.biUnion N').image (fun j => (Sum.inl (tr j) : AuxVert W D)) ⊆
        G \ Nst.biUnion id := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      obtain ⟨hjFs, hjN⟩ := Finset.mem_sdiff.1 hj
      refine Finset.mem_sdiff.2 ⟨mem_image_of_mem _ hjFs, fun h => hjN ?_⟩
      obtain ⟨i, hi⟩ := hinlN j (mem_inter.1 hjFs).2 h
      exact mem_biUnion.2 ⟨i, mem_univ _, hi⟩
    have h3 : ((F ∩ s'') \ univ.biUnion N').card ≤ (G \ Nst.biUnion id).card := by
      rw [← card_image_of_injOn (hinj.mono (coe_subset.2 (sdiff_subset.trans inter_subset_right)))]
      exact card_le_card h2
    have hGmem : G ∈ Faux := mem_union_right _ (mem_image_of_mem _ hF)
    have hb := hNst G hGmem
    have hGF : (G.card : ℝ) ≤ F.card := by
      rw [hGcard]
      exact_mod_cast card_le_card inter_subset_left
    have hmain := abs_sub_le_of_large (Nat.cast_nonneg _)
      (by exact_mod_cast card_le_card sdiff_subset) hγ0.le hγ1.le
      (by positivity : (0 : ℝ) ≤ 4 * (2 * β)) (Real.rpow_nonneg (Nat.cast_nonneg D) _) hb
    have hfin : ((F \ univ.biUnion N).card : ℝ) ≤ (G \ Nst.biUnion id).card := by
      exact_mod_cast (card_le_card h1).trans h3
    have hmaxF : (F.card : ℝ) ≤ max (F.card : ℝ) D := le_max_left _ _
    have hmaxD : (D : ℝ) ≤ max (F.card : ℝ) D := le_max_right _ _
    have hmax0 : (0 : ℝ) ≤ max (F.card : ℝ) D := le_trans (Nat.cast_nonneg _) hmaxF
    have hup := (abs_le.1 hmain).2
    have hγG : γ * G.card ≤ γ * F.card := mul_le_mul_of_nonneg_left hGF hγ0.le
    have hβG : β * G.card ≤ β * max (F.card : ℝ) D :=
      mul_le_mul_of_nonneg_left (hGF.trans hmaxF) hβ0.le
    have hκD : κ / 2 * D ≤ κ / 2 * max (F.card : ℝ) D :=
      mul_le_mul_of_nonneg_left hmaxD (by linarith)
    have hβκm : 16 * β * max (F.card : ℝ) D ≤ κ * max (F.card : ℝ) D :=
      mul_le_mul_of_nonneg_right (by linarith) hmax0
    linarith
  refine ⟨N, ⟨fun i => ⟨hNsub i, hNmatch i⟩, hNdisj⟩, fun i => ⟨?_, ?_⟩, hpr, hfe⟩
  · intro j hj
    exact (hmemN i j).2 (Or.inl hj)
  · intro j hj
    obtain ⟨hjN, hjM⟩ := Finset.mem_sdiff.1 hj
    rcases (hmemN i j).1 hjN with h | h | ⟨-, h⟩
    · exact absurd h hjM
    · exact hs''s' ((hmemN' i j).1 h).1
    · exact filter_subset _ _ h

/-- **Nibble lemma (Lemma 8.1), from Corollary 4.3.** Assume Corollary 4.3 (in the form: for
$r \ge 2$, $\kappa, \gamma \in (0, 1)$ and all sufficiently large $n$, every $r$-uniform linear
hypergraph on $n$ vertices with all degrees in $[(1 - \kappa) D, (1 + \kappa) D]$ for a real
$D \ge n^{1/100}$, and every family $\mathcal F$ of vertex sets with $|\mathcal F| \le
n^{2 \log n}$, admit a matching $M$ with $\bigl||S \setminus V(M)| - \gamma |S|\bigr| \le
4\kappa |S|$ for all $S \in \mathcal F$ with $|S| \ge D^{1/20}$). Then Lemma 8.1 holds in the
following form.

There are $\kappa_0, \gamma_0 > 0$ such that for all $\kappa \in (0, \kappa_0)$ and
$\gamma \in (0, \gamma_0)$ there are $r_0$ and $\beta_0 > 0$ such that for all integers
$r \ge r_0$ and all $\beta \in (0, \beta_0)$ there is $n_0$ such that for all $n \ge n_0$ and
every integer $D$ with $n^{1/2} \le D \le n$ the following holds. Let $H = (E_i)_{i \in s}$ be
a linear multi-hypergraph on a set $V$ of $n$ vertices: a family of subsets of $V$ indexed by a
finite set $s$ with $|E_i \cap E_j| \le 1$ for distinct $i, j \in s$. Let $H' = (E_i)_{i \in s'}$
with $s' \subseteq s$, such that $|E_i| \le r$ for $i \in s'$ and $|d_{H'}(w) - D| \le \beta D$
for every $w \in V$, where $d_{H'}(w)$ is the number of $i \in s'$ with $w \in E_i$. Let
$\mathcal F_V$ be a family of subsets of $V$ and $\mathcal F_E$ a family of subsets of $s'$,
with $|\mathcal F_V|, |\mathcal F_E| \le n^{\log n}$ ($\log$ the natural logarithm). Let
$M_1, \dots, M_D \subseteq s \setminus s'$ be pairwise disjoint matchings (sets of indices whose
edges are pairwise disjoint) with $|V(M_i)| \le \beta D$, where $V(M) = \bigcup_{j \in M} E_j$,
such that every edge $E_e$, $e \in s'$, meets $V(M_i)$ for at most $\beta D$ indices $i$. Then
there are pairwise disjoint matchings $N_1, \dots, N_D \subseteq s$ such that

* (8.1.1) $M_i \subseteq N_i$ and $N_i \setminus M_i \subseteq s'$;
* (8.1.2) each $N_i$ is $(\gamma, \kappa)$-pseudorandom with respect to $\mathcal F_V$:
  $\bigl||F \setminus V(N_i)| - \gamma |F|\bigr| \le \kappa n$ for every $F \in \mathcal F_V$;
* (8.1.3) $\bigl|F \setminus \bigcup_j N_j\bigr| \le \gamma |F| + \kappa \max(|F|, D)$ for every
  $F \in \mathcal F_E$.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Lemma 8.1. -/
theorem lemma_8_1 (h43 : Cor43Statement) : Lemma81Statement := by
  have small : ∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < c := fun c hc =>
    (eventually_mem_nhdsWithin.mono fun x hx => Set.mem_Ioi.1 hx).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc))
  filter_upwards [(small 1 one_pos).prod_inl _, (small 1 one_pos).prod_inr _] with κγ hκ hγ
  obtain ⟨κ, γ⟩ := κγ
  obtain ⟨hκ0, hκ1⟩ := hκ
  obtain ⟨hγ0, hγ1⟩ := hγ
  dsimp only at hκ0 hκ1 hγ0 hγ1 ⊢
  filter_upwards [(eventually_ge_atTop 2).prod_inl _,
    (small (κ / 18) (by linarith)).prod_inr _] with rβ hr hβ
  obtain ⟨r, β⟩ := rβ
  obtain ⟨hβ0, hβκ⟩ := hβ
  dsimp only at hr hβ0 hβκ ⊢
  have hcor := cor43_on_support h43 (r := r + 1) (by omega) (κ := 2 * β)
    ⟨by linarith, by linarith⟩ (γ := γ) ⟨hγ0, hγ1⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hcor
  obtain ⟨X0, hX0⟩ := eventually_atTop.1
    (eventually_rpow_le_mul (a := 1 / 20) (by norm_num) (c := κ / 2) (by linarith))
  have hsqrt : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop 9,
    eventually_ge_atTop (36 * r ^ 2),
    eventually_nat_rpow_le_mul (a := 1 / 20) (by norm_num) (c := κ / 2) (by linarith),
    hsqrt.eventually_ge_atTop (max X0 2)] with n hnN0 hn9 hnr hn20 hnX
  intro D hD1 hD2 V _ _ hV ι _ E s s' hlin hs' hcard hdeg FV FE hFE hFV hFEc M hM hMc hMe
  have hDX : X0 ≤ (D : ℝ) := ((le_max_left _ _).trans hnX).trans hD1
  have hD3 : 2 ≤ D := by
    have : (2 : ℝ) ≤ D := ((le_max_right _ _).trans hnX).trans hD1
    exact_mod_cast this
  exact nibble_core hr hγ0 hγ1 hβ0 (by linarith) (by linarith) hN0 hnN0 hn9 hnr hn20 hD1 hD2
    hD3 (hX0 D hDX) hV E s s' hlin hs' hcard hdeg FV FE hFE hFV hFEc M hM hMc hMe

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
