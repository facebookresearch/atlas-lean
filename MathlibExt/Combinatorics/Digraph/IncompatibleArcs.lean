/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.SafeSequences
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Pairwise
public import Mathlib.Order.Defs.Unbundled
import Mathlib.Data.List.Chain

/-!
# Incompatible arcs across a gap of a topological order

Two arcs of a digraph are compatible when some directed path contains both, and incompatible
otherwise. For a topological order `σ` of a finite digraph and a natural number `i`, the arcs
`(u, v)` with `σ u < i ≤ σ v` cross the gap `i`. In an `s`-`t` DAG (no directed cycle, every
vertex reachable from `s`, every vertex reaching `t`) and for `0 < i < |V|`, the arcs crossing
the gap `i` are pairwise incompatible and every other arc is compatible with one of them, so
they form a maximal set of pairwise incompatible arcs. This is the cut-set step of the BinPacker
transcript assembler, where the digraph is a splicing graph with an added source and sink.

## Lean conventions

* Arcs are pairs `e : V × V` with `G.Adj e.1 e.2`. Directed paths are the lists of
  `Digraph.paths` (consecutive vertices joined by arcs, no repeated vertex), and a pair
  `(u, v)` lies on a list `p` when `[u, v]` is a contiguous sublist of `p` (`List.IsInfix`).
* A topological order is a bijection `σ : V ≃ Fin (Fintype.card V)` with
  `Digraph.IsTopologicalOrder`, so positions are counted from `0`. A source listing
  `v₁, …, v_{|V|}` with `σ vₖ = k - 1` puts the gap between positions `i` and `i + 1` at the
  gap `i` here.
* The `s`-`t` DAGs are `MathlibExt.Combinatorics.Digraph.SafeSequences.IsSTDAG`, and maximality
  is Mathlib's `Maximal` for inclusion of sets of pairs.

## Main results

* `Digraph.IsTopologicalOrder.pairwise_not_arcsCompatible_gapArcs`: for every topological order,
  two distinct arcs crossing the same gap are incompatible.
* `Digraph.IsTopologicalOrder.val_source_eq_zero`, `Digraph.IsTopologicalOrder.val_sink_add_one`:
  in an `s`-`t` DAG every topological order puts `s` first and `t` last.
* `Digraph.exists_arcsCompatible_mem_gapArcs`: in an `s`-`t` DAG with a topological order, for
  `0 < i < |V|` every arc that does not cross the gap `i` is compatible with an arc crossing it.
* `Digraph.maximal_isIncompatibleArcSet_gapArcs`: under the same hypotheses the arcs crossing
  the gap `i` form a maximal set of pairwise incompatible arcs.
* `Digraph.exists_mem_paths_isPath_infix`: in an `s`-`t` DAG every arc lies on a directed path
  from `s` to `t`.
* `Digraph.isSTDAG_iff`: a digraph is an `s`-`t` DAG if and only if it has no directed cycle and
  every vertex lies on an `s`-`t` path.

## References

* J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker:
  packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Computational Biology
  12(2) (2016) e1004772, Methods, Sections 2 and 3,
  <https://doi.org/10.1371/journal.pcbi.1004772> (PMC4760927).
-/

@[expose] public section

namespace Digraph

open MathlibExt.Combinatorics.Digraph.SafeSequences (IsSTDAG IsPath)

variable {V : Type*}

/-- **Compatible arcs.** Two pairs of vertices `e` and `f` are compatible in a digraph `G` when
some directed path of `G` (a list in `Digraph.paths`: consecutive vertices joined by arcs of `G`
and no repeated vertex) contains both as pairs of consecutive entries, that is, `[e.1, e.2]` and
`[f.1, f.2]` are contiguous sublists (`List.IsInfix`) of that path. The pairs are incompatible
when no such path exists.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (compatible and incompatible edges). -/
def ArcsCompatible (G : Digraph V) (e f : V × V) : Prop :=
  ∃ p ∈ G.paths, [e.1, e.2] <:+: p ∧ [f.1, f.2] <:+: p

/-- **Incompatible arc set.** A set `S` of pairs of vertices is an incompatible arc set of a
digraph `G` when every member `e` of `S` is an arc of `G` (`G.Adj e.1 e.2`) and any two distinct
members of `S` are incompatible in `G`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (sets of pairwise incompatible edges). -/
def IsIncompatibleArcSet (G : Digraph V) (S : Set (V × V)) : Prop :=
  (∀ e ∈ S, G.Adj e.1 e.2) ∧ S.Pairwise fun e f => ¬ G.ArcsCompatible e f

/-- **Arcs crossing a gap of a vertex order.** For a digraph `G` on a finite type, a bijection
`σ : V ≃ Fin (Fintype.card V)` and a natural number `i`, the set of arcs `(u, v)` of `G` with
`σ u < i ≤ σ v`. When `σ` lists the vertices as `v₁, …, v_{|V|}` with `σ vₖ = k - 1`, these
are the arcs `(v_a, v_b)` with `a ≤ i < b`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (edges crossing two consecutive nodes of a
topologically ordered splicing graph). -/
def gapArcs [Fintype V] (G : Digraph V) (σ : V ≃ Fin (Fintype.card V)) (i : ℕ) :
    Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ (σ e.1 : ℕ) < i ∧ i ≤ (σ e.2 : ℕ)}

variable {G : Digraph V}

/-- **Compatibility is symmetric.** For a digraph `G` and pairs of vertices `e` and `f`, if `e`
is compatible with `f` in `G`, then `f` is compatible with `e` in `G`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (compatible edges). -/
theorem ArcsCompatible.symm {e f : V × V} (h : G.ArcsCompatible e f) : G.ArcsCompatible f e := by
  obtain ⟨p, hp, he, hf⟩ := h
  exact ⟨p, hp, hf, he⟩

/-- **Compatible pairs are arcs.** For a digraph `G` and pairs of vertices `e` and `f`, if `e`
is compatible with `f` in `G`, then `e` is an arc of `G`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (compatible edges). -/
theorem ArcsCompatible.adj {e f : V × V} (h : G.ArcsCompatible e f) : G.Adj e.1 e.2 := by
  obtain ⟨p, hp, he, -⟩ := h
  exact List.isChain_pair.mp (hp.1.infix he)

/-- **Positions increase along walks.** For a digraph `G` on a finite type with a topological
order `σ`, if `b` is reachable from `a` by a directed walk (the reflexive-transitive closure of
adjacency), then `σ a ≤ σ b`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (each edge of a canonical splicing graph goes forward
in the linear order of the nodes). -/
theorem IsTopologicalOrder.le_of_reflTransGen [Fintype V] {σ : V ≃ Fin (Fintype.card V)}
    (hσ : G.IsTopologicalOrder σ) {a b : V} (h : Relation.ReflTransGen G.Adj a b) :
    σ a ≤ σ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (hσ hbc).le

private theorem pairwise_lt_of_isChain [Fintype V] {σ : V ≃ Fin (Fintype.card V)}
    (hσ : G.IsTopologicalOrder σ) {p : List V} (hp : p.IsChain G.Adj) :
    p.Pairwise fun a b => (σ a : ℕ) < σ b := by
  have hmap : (p.map σ).IsChain (· < ·) :=
    List.isChain_map σ |>.mpr (hp.imp fun _ _ hab => hσ hab)
  exact (List.pairwise_map.mp (List.isChain_iff_pairwise.mp hmap)).imp fun h => h

private theorem le_or_le_of_infix {f : V → ℕ} {l : List V}
    (hl : l.Pairwise fun a b => f a < f b) {u v : V} (huv : [u, v] <:+: l) {x : V}
    (hx : x ∈ l) : f x ≤ f u ∨ f v ≤ f x := by
  obtain ⟨s, t, rfl⟩ := huv
  obtain ⟨hl₁, -, hl₃⟩ := List.pairwise_append.mp hl
  obtain ⟨-, -, hl₁₃⟩ := List.pairwise_append.mp hl₁
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (hl₁₃ x hx u (by simp)).le
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
  · exact Or.inr (hl₃ v (by simp) x hx).le

/-- **Arcs crossing one gap are pairwise incompatible.** For a digraph `G` on a finite type
with a topological order `σ` and any natural number `i`, two distinct arcs crossing the gap `i`
(members of `G.gapArcs σ i`) are incompatible: no directed path contains both.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (the edges crossing two consecutive nodes are pairwise
incompatible). -/
theorem IsTopologicalOrder.pairwise_not_arcsCompatible_gapArcs [Fintype V]
    {σ : V ≃ Fin (Fintype.card V)} (hσ : G.IsTopologicalOrder σ) (i : ℕ) :
    (G.gapArcs σ i).Pairwise fun e f => ¬ G.ArcsCompatible e f := by
  rintro ⟨u, v⟩ ⟨-, hu, hv⟩ ⟨u', v'⟩ ⟨-, hu', hv'⟩ hne ⟨p, hp, he, hf⟩
  dsimp only at hu hv hu' hv' he hf
  have hpw := pairwise_lt_of_isChain hσ hp.1
  have h₁ := le_or_le_of_infix hpw he (hf.subset (by simp : u' ∈ [u', v']))
  have h₂ := le_or_le_of_infix hpw hf (he.subset (by simp : u ∈ [u, v]))
  have h₃ := le_or_le_of_infix hpw he (hf.subset (by simp : v' ∈ [u', v']))
  have h₄ := le_or_le_of_infix hpw hf (he.subset (by simp : v ∈ [u, v]))
  have huu : (σ u : ℕ) = σ u' := by omega
  have hvv : (σ v : ℕ) = σ v' := by omega
  exact hne (Prod.ext (σ.injective (Fin.ext huu)) (σ.injective (Fin.ext hvv)))

/-- **Arcs crossing one gap form an incompatible arc set.** For a digraph `G` on a finite type
with a topological order `σ` and any natural number `i`, the arcs crossing the gap `i` form an
incompatible arc set of `G`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (the edges crossing two consecutive nodes are pairwise
incompatible). -/
theorem IsTopologicalOrder.isIncompatibleArcSet_gapArcs [Fintype V]
    {σ : V ≃ Fin (Fintype.card V)} (hσ : G.IsTopologicalOrder σ) (i : ℕ) :
    G.IsIncompatibleArcSet (G.gapArcs σ i) :=
  ⟨fun _ he => he.1, hσ.pairwise_not_arcsCompatible_gapArcs i⟩

/-- **The source comes first.** For a digraph `G` on a finite type that is an `s`-`t` DAG and a
topological order `σ` of `G`, the source `s` has position `0`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Sections 2 and 3 (topological ordering; the added source). -/
theorem IsTopologicalOrder.val_source_eq_zero [Fintype V] {σ : V ≃ Fin (Fintype.card V)}
    (hσ : G.IsTopologicalOrder σ) {s t : V} (hst : IsSTDAG G s t) : (σ s : ℕ) = 0 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have h := hσ.le_of_reflTransGen (hst.reach_source (σ.symm ⟨0, hpos⟩))
  rw [Equiv.apply_symm_apply] at h
  have h' : (σ s : ℕ) ≤ 0 := h
  omega

/-- **The sink comes last.** For a digraph `G` on a finite type that is an `s`-`t` DAG and a
topological order `σ` of `G`, the sink `t` has position `|V| - 1`, that is,
`σ t + 1 = Fintype.card V`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Sections 2 and 3 (topological ordering; the added sink). -/
theorem IsTopologicalOrder.val_sink_add_one [Fintype V] {σ : V ≃ Fin (Fintype.card V)}
    (hσ : G.IsTopologicalOrder σ) {s t : V} (hst : IsSTDAG G s t) :
    (σ t : ℕ) + 1 = Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  have h := hσ.le_of_reflTransGen (hst.reach_sink (σ.symm ⟨Fintype.card V - 1, by omega⟩))
  rw [Equiv.apply_symm_apply] at h
  have h' : Fintype.card V - 1 ≤ (σ t : ℕ) := h
  have := (σ t).isLt
  omega

private theorem exists_isChain_of_reflTransGen {a b : V}
    (h : Relation.ReflTransGen G.Adj a b) :
    ∃ l, (a :: l).IsChain G.Adj ∧ (a :: l).getLast? = some b := by
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen h
  exact ⟨l, hl, by rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a l), hlast]⟩

private theorem exists_cross (f : V → ℕ) (i : ℕ) :
    ∀ (l : List V) (a b : V), (a :: l).getLast? = some b → f a < i → i ≤ f b →
      ∃ x y, [x, y] <:+: a :: l ∧ f x < i ∧ i ≤ f y
  | [], a, b, hab, ha, hb => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hab
      subst hab
      omega
  | d :: l, a, b, hab, ha, hb => by
      by_cases hd : i ≤ f d
      · exact ⟨a, d, ⟨[], l, rfl⟩, ha, hd⟩
      · rw [List.getLast?_cons_cons] at hab
        obtain ⟨x, y, hxy, hx, hy⟩ := exists_cross f i l d b hab (by omega) hb
        exact ⟨x, y, List.infix_cons hxy, hx, hy⟩

/-- **Every other arc is compatible with a crossing arc.** Let `G` be a digraph on a finite type
that is an `s`-`t` DAG, let `σ` be a topological order of `G` and let `i` be a natural number
with `0 < i < |V|`. Then every arc `e` of `G` that does not cross the gap `i` is compatible with
some arc `f` crossing the gap `i`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (the edges crossing two consecutive nodes form a
maximal set of pairwise incompatible edges). -/
theorem exists_arcsCompatible_mem_gapArcs [Fintype V] {σ : V ≃ Fin (Fintype.card V)}
    (hσ : G.IsTopologicalOrder σ) {s t : V} (hst : IsSTDAG G s t) {i : ℕ} (hi₀ : 0 < i)
    (hi : i < Fintype.card V) {e : V × V} (he : G.Adj e.1 e.2) (hne : e ∉ G.gapArcs σ i) :
    ∃ f ∈ G.gapArcs σ i, G.ArcsCompatible e f := by
  obtain ⟨u, v⟩ := e
  dsimp only at he
  have huv : (σ u : ℕ) < σ v := hσ he
  have hcase : (σ v : ℕ) < i ∨ i ≤ (σ u : ℕ) := by
    by_contra hc
    exact hne (show G.Adj u v ∧ (σ u : ℕ) < i ∧ i ≤ (σ v : ℕ) from ⟨he, by omega, by omega⟩)
  rcases hcase with hv | hu
  · obtain ⟨l, hl, hlast⟩ := exists_isChain_of_reflTransGen (hst.reach_sink v)
    have hit : i ≤ (σ t : ℕ) := by
      have h := hσ.le_of_reflTransGen (hst.reach_sink (σ.symm ⟨i, hi⟩))
      rw [Equiv.apply_symm_apply] at h
      exact h
    obtain ⟨x, y, hxy, hx, hy⟩ := exists_cross (fun w => (σ w : ℕ)) i l v t hlast hv hit
    have hch : (u :: v :: l).IsChain G.Adj := List.IsChain.cons_cons he hl
    exact ⟨(x, y), ⟨List.isChain_pair.mp (hl.infix hxy), hx, hy⟩, u :: v :: l,
      ⟨hch, hst.isAcyclic.nodup_of_isChain hch⟩, ⟨[], l, rfl⟩, List.infix_cons hxy⟩
  · obtain ⟨l, hl, hlast⟩ := exists_isChain_of_reflTransGen (hst.reach_source u)
    have hsi : (σ s : ℕ) < i := by
      have h := hσ.le_of_reflTransGen (hst.reach_source (σ.symm ⟨i - 1, by omega⟩))
      rw [Equiv.apply_symm_apply] at h
      have h' : (σ s : ℕ) ≤ i - 1 := h
      omega
    obtain ⟨x, y, hxy, hx, hy⟩ := exists_cross (fun w => (σ w : ℕ)) i l s u hlast hsi hu
    obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hlast
    have hch : (s :: l ++ [v]).IsChain G.Adj := by
      refine hl.append (List.isChain_singleton v) ?_
      intro a ha b hb
      rw [hlast, Option.mem_some_iff] at ha
      rw [List.head?_singleton, Option.mem_some_iff] at hb
      subst ha hb
      exact he
    refine ⟨(x, y), ⟨List.isChain_pair.mp (hl.infix hxy), hx, hy⟩, s :: l ++ [v],
      ⟨hch, hst.isAcyclic.nodup_of_isChain hch⟩, ⟨l', [], by simp [hl']⟩,
      hxy.trans (List.prefix_append (s :: l) [v]).isInfix⟩

/-- **Arcs crossing a gap form a maximal incompatible arc set.** Let `G` be a digraph on a
finite type that is an `s`-`t` DAG, let `σ` be a topological order of `G` and let `i` be a
natural number with `0 < i < |V|`. Then the arcs crossing the gap `i` form an incompatible arc
set of `G`, and no incompatible arc set of `G` strictly contains it.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (the edges crossing two consecutive nodes form a
maximal set of pairwise incompatible edges). -/
theorem maximal_isIncompatibleArcSet_gapArcs [Fintype V] {σ : V ≃ Fin (Fintype.card V)}
    (hσ : G.IsTopologicalOrder σ) {s t : V} (hst : IsSTDAG G s t) {i : ℕ} (hi₀ : 0 < i)
    (hi : i < Fintype.card V) : Maximal G.IsIncompatibleArcSet (G.gapArcs σ i) := by
  refine ⟨hσ.isIncompatibleArcSet_gapArcs i, fun T hT hsub e he => ?_⟩
  by_contra hne
  obtain ⟨f, hf, hcomp⟩ := exists_arcsCompatible_mem_gapArcs hσ hst hi₀ hi (hT.1 e he) hne
  exact hT.2 he (hsub hf) (fun h => hne (h ▸ hf)) hcomp

/-- **Every arc lies on a path from the source to the sink.** For a digraph `G` on a finite type
that is an `s`-`t` DAG and an arc `(u, v)` of `G`, some directed path of `G` (a list in
`Digraph.paths`) starts at `s`, ends at `t` and contains `[u, v]` as a contiguous sublist.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods (edge-path-covers explaining all the observed splicing events)
and Section 3 (the added source and sink). -/
theorem exists_mem_paths_isPath_infix [Finite V] {s t : V} (hst : IsSTDAG G s t) {u v : V}
    (huv : G.Adj u v) : ∃ p ∈ G.paths, IsPath G s t p ∧ [u, v] <:+: p := by
  obtain ⟨l₁, h₁, e₁⟩ := exists_isChain_of_reflTransGen (hst.reach_source u)
  obtain ⟨l₂, h₂, e₂⟩ := exists_isChain_of_reflTransGen (hst.reach_sink v)
  obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp e₁
  have hch : (s :: l₁ ++ v :: l₂).IsChain G.Adj := by
    refine h₁.append h₂ ?_
    intro a ha b hb
    rw [e₁, Option.mem_some_iff] at ha
    rw [List.head?_cons, Option.mem_some_iff] at hb
    subst ha hb
    exact huv
  refine ⟨s :: l₁ ++ v :: l₂, ⟨hch, hst.isAcyclic.nodup_of_isChain hch⟩, ⟨hch, rfl, ?_⟩,
    ⟨l', l₂, by simp [hl']⟩⟩
  rw [List.getLast?_append, e₂]
  rfl

private theorem reflTransGen_of_isChain {l : List V} {a b : V} (hl : l.IsChain G.Adj)
    (ha : l.head? = some a) (hb : l.getLast? = some b) : Relation.ReflTransGen G.Adj a b := by
  cases l with
  | nil => simp at ha
  | cons c l =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil c l), Option.some.injEq] at hb
      exact List.relationReflTransGen_of_exists_isChain_cons l hl hb

/-- **Vertices of an `s`-`t` DAG lie on `s`-`t` paths.** For a digraph `G` and vertices `s` and
`t`, `G` is an `s`-`t` DAG (no directed cycle, every vertex reachable from `s`, every vertex
reaching `t`) if and only if `G` has no directed cycle and every vertex `v` lies on some
`s`-`t` path, that is, on a list of vertices from `s` to `t` whose consecutive entries are
joined by arcs of `G`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3 (the source and sink added to a splicing graph). -/
theorem isSTDAG_iff {s t : V} :
    IsSTDAG G s t ↔ G.IsAcyclic ∧ ∀ v, ∃ p, IsPath G s t p ∧ v ∈ p := by
  constructor
  · intro hst
    refine ⟨hst.isAcyclic, fun v => ?_⟩
    obtain ⟨l₁, h₁, e₁⟩ := exists_isChain_of_reflTransGen (hst.reach_source v)
    obtain ⟨l₂, h₂, e₂⟩ := exists_isChain_of_reflTransGen (hst.reach_sink v)
    have hch : (s :: l₁ ++ l₂).IsChain G.Adj := by
      refine h₁.append (List.isChain_cons.mp h₂).2 ?_
      intro a ha b hb
      rw [e₁, Option.mem_some_iff] at ha
      subst ha
      exact (List.isChain_cons.mp h₂).1 b hb
    refine ⟨s :: l₁ ++ l₂, ⟨hch, rfl, ?_⟩, List.mem_append_left _ (List.mem_of_getLast? e₁)⟩
    rw [List.getLast?_append]
    cases l₂ with
    | nil => simpa [e₁] using e₂
    | cons c l =>
        rw [List.getLast?_cons_cons] at e₂
        rw [e₂]
        rfl
  · rintro ⟨hacyc, h⟩
    refine ⟨hacyc, fun v => ?_, fun v => ?_⟩
    · obtain ⟨p, ⟨hch, hh, -⟩, hv⟩ := h v
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hv
      exact reflTransGen_of_isChain (List.isChain_split.mp hch).1
        (by simpa [List.head?_append] using hh) (by simp)
    · obtain ⟨p, ⟨hch, -, hl⟩, hv⟩ := h v
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hv
      exact reflTransGen_of_isChain (List.isChain_split.mp hch).2 rfl
        (by simpa [List.getLast?_append] using hl)

end Digraph
