/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Graham–Pollak biclique partition theorem

Label vertices by rationals. Recording the total label sum and the sums on the left shores of
a partition of a complete graph gives an injective linear map: for a vector in its kernel, the
partition identity forces the sum of its squared labels to vanish. This argument still works if
restricting the shores to a clique makes some of them empty.
-/

namespace SimpleGraph

open Finset

variable {V ι : Type*}

/-- **Edge partition by bicliques.** Each indexed pair of shores consists of disjoint nonempty
finite vertex sets, with every edge between them present in the graph. Every graph edge crosses
exactly one such pair. Edges inside a shore need not be absent from the original graph.

Source: S. M. Cioabă, A. Kündgen and J. Verstraëte, *On decompositions of complete hypergraphs*,
[§1, pp. 1–2 of the authors’ copy](https://www.math.ucsd.edu/~jverstra/AGP_JCTA3.pdf#page=1),
for the graph case of an edge partition into complete multipartite subgraphs. -/
@[expose] public def IsBicliquePartition (G : SimpleGraph V) (L R : ι → Finset V) : Prop :=
  (∀ i, (L i).Nonempty ∧ (R i).Nonempty ∧ G.IsCompleteBetween (L i) (R i)) ∧
  ∀ u v, G.Adj u v → ∃! i, u ∈ L i ∧ v ∈ R i ∨ v ∈ L i ∧ u ∈ R i

section Lower

variable [Fintype V] [Fintype ι] [DecidableEq V]

private def term (S T : Finset V) (u v : V) (x : V → ℚ) : ℚ :=
  if u ∈ S ∧ v ∈ T then x u * x v else 0

private lemma sum_term (S T : Finset V) (x : V → ℚ) :
    ∑ u, ∑ v, term S T u v x = (∑ u ∈ S, x u) * ∑ v ∈ T, x v := by
  simp only [term, Finset.sum_mul, Finset.mul_sum]
  simpa [ite_and, sum_ite_irrel] using
    (sum_comm (s := S) (t := T) (f := fun u v => x u * x v))

omit [DecidableEq V] in
private lemma partition_identity (L R : ι → Finset V) (hd : ∀ i, Disjoint (L i) (R i))
    (hc : ∀ u v : V, u ≠ v → ∃! i, u ∈ L i ∧ v ∈ R i ∨ v ∈ L i ∧ u ∈ R i) (x : V → ℚ) :
    (∑ v, x v)^2 = (∑ v, x v ^ 2) + 2 * ∑ i, (∑ u ∈ L i, x u) * ∑ v ∈ R i, x v := by
  classical
  let W (i : ι) (u v : V) := term (L i) (R i) u v x + term (R i) (L i) u v x
  have same (u v : V) : x u * x v = (if u = v then x u ^ 2 else 0) + ∑ i, W i u v := by
    by_cases eq : u = v
    · subst v
      have hz (i : ι) : W i u u = 0 := by
        have h : ¬(u ∈ L i ∧ u ∈ R i) := fun h => Finset.disjoint_left.mp (hd i) h.1 h.2
        simp [W, term, h, show ¬(u ∈ R i ∧ u ∈ L i) from fun z => h z.symm]
      simp [hz, sq]
    · obtain ⟨j, hj, hjuniq⟩ := hc u v eq
      rw [Finset.sum_eq_single j, ite_eq_right eq, zero_add]
      · rcases hj with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · simp [W, term, hu, hv, Finset.disjoint_left.mp (hd j) hu]
        · simp [W, term, hu, hv, Finset.disjoint_left.mp (hd j) hv]
      · intro i _ hij
        have hn : ¬(u ∈ L i ∧ v ∈ R i ∨ v ∈ L i ∧ u ∈ R i) := fun h => hij (hjuniq i h)
        simp [W, term, not_or.mp hn |>.1, show ¬(u ∈ R i ∧ v ∈ L i) from
          fun h => hn (Or.inr h.symm)]
      · simp
  calc
    _ = ∑ u, ∑ v, x u * x v := by rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ = ∑ u, ∑ v, ((if u = v then x u ^ 2 else 0) + ∑ i, W i u v) := by
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => same u v
    _ = (∑ u, x u ^ 2) + ∑ i, ∑ u, ∑ v, W i u v := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
      congr 1
      calc
        _ = ∑ u, ∑ i, ∑ v, W i u v := sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    _ = _ := by
      simp only [W, sum_add_distrib, sum_term]
      rw [show (∑ i, (∑ u ∈ R i, x u) * ∑ v ∈ L i, x v) =
          ∑ i, (∑ v ∈ L i, x v) * ∑ u ∈ R i, x u from sum_congr rfl fun _ _ => mul_comm ..]
      ring

omit [DecidableEq V] in
private lemma blocks_bound (L R : ι → Finset V) (hd : ∀ i, Disjoint (L i) (R i))
    (hc : ∀ u v : V, u ≠ v → ∃! i, u ∈ L i ∧ v ∈ R i ∨ v ∈ L i ∧ u ∈ R i) :
    Fintype.card V ≤ Fintype.card ι + 1 := by
  classical
  let shores : Option ι → Finset V := fun i => i.elim univ L
  let F : (V → ℚ) →ₗ[ℚ] (Option ι → ℚ) := LinearMap.pi fun i => ∑ v ∈ shores i, LinearMap.proj v
  have eval (x : V → ℚ) (i) : F x i = ∑ v ∈ shores i, x v := by
    simp [F, LinearMap.sum_apply]
  have inj : Function.Injective F := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x hx
    have ht : ∑ v, x v = 0 := by simpa [eval, shores] using congrFun hx none
    have hL (i) : ∑ v ∈ L i, x v = 0 := by simpa [eval, shores] using congrFun hx (some i)
    have h := partition_identity L R hd hc x
    simp [ht, hL] at h
    ext v
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) fun i _ => sq_nonneg (x i)).mp h.symm v
      (mem_univ v)
    simpa using hz))
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_option] using
    F.finrank_le_finrank_of_injective inj

end Lower

/-- **Clique lower bound on the number of bicliques in a partition.** If a simple graph has an
edge partition into $m$ bicliques with finite shores, its clique number is at most $m+1$.

Source: Graham–Pollak as stated in S. Vishwanathan, *A Counting Proof of the Graham Pollak
Theorem*, [Theorem 1, pp. 1–2](https://arxiv.org/pdf/1007.1553v2#page=1), for a complete graph;
the clique bound follows by restricting the partition. -/
public theorem IsBicliquePartition.cliqueNum_le [Fintype ι] {G : SimpleGraph V}
    {L R : ι → Finset V} (h : G.IsBicliquePartition L R) : G.cliqueNum ≤ Fintype.card ι + 1 := by
  classical
  obtain ⟨S, hc, hcard⟩ := G.exists_isNClique_cliqueNum
  let cut (A : Finset V) : Finset S := univ.filter fun u => u.val ∈ A
  have hd i : Disjoint (cut (L i)) (cut (R i)) := Finset.disjoint_left.mpr fun x hx hy =>
    Set.disjoint_left.mp (h.1 i).2.2.disjoint (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have num := blocks_bound (fun i => cut (L i)) (fun i => cut (R i)) hd (fun u v huv => by
    simpa [cut] using h.2 u.val v.val (hc u.property v.property (Subtype.coe_ne_coe.mpr huv)))
  simpa only [Fintype.card_coe, hcard] using num

-- On ordered vertices each edge belongs to the star centered at its smaller endpoint.
private lemma star_partition {n : ℕ} (e : V ≃ Fin (n + 1)) :
    ∃ L R : Fin n → Finset V, (⊤ : SimpleGraph V).IsBicliquePartition L R := by
  classical
  let := Fintype.ofEquiv _ e.symm
  let L (i : Fin n) : Finset V := {e.symm i.castSucc}
  let R (i : Fin n) := univ.filter fun v => i.castSucc < e v
  have left (i : Fin n) (v : V) : v ∈ L i ↔ e v = i.castSucc := by
    simp [L, Equiv.eq_symm_apply]
  have right (i : Fin n) (v : V) : v ∈ R i ↔ i.castSucc < e v := by simp [R]
  refine ⟨L, R, fun i => ⟨singleton_nonempty _, ⟨e.symm (Fin.last n), ?_⟩, ?_⟩, ?_⟩
  · rw [right, e.apply_symm_apply]; exact i.isLt
  · intro u hu v hv eq
    subst v
    exact (lt_irrefl _) ((left i u).mp hu ▸ (right i u).mp hv)
  · intro u v hne
    simp only [left, right]
    have h : e u ≠ e v := e.injective.ne hne
    have ordered (a b : Fin (n + 1)) (hab : a < b) :
        ∃! i : Fin n, a = i.castSucc ∧ i.castSucc < b ∨ b = i.castSucc ∧ i.castSucc < a := by
      let i : Fin n := ⟨a.val, by have := b.isLt; change a.val < b.val at hab; omega⟩
      have eq : i.castSucc = a := Fin.ext rfl
      refine ⟨i, Or.inl ⟨eq.symm, eq ▸ hab⟩, ?_⟩
      rintro j (⟨hj, _⟩ | ⟨hj, hja⟩)
      · exact Fin.ext (congrArg (fun t : Fin (n + 1) => t.val) hj.symm)
      · exact (hab.asymm (hj ▸ hja)).elim
    rcases lt_or_gt_of_ne h with h | h
    · exact ordered _ _ h
    · simpa only [or_comm] using ordered _ _ h

/-- **Graham–Pollak theorem.** Among edge partitions of a complete graph on $n\ge1$ vertices
into nonempty complete bipartite subgraphs, the least number of parts is $n-1$. The one-vertex
graph has the empty partition.

Sources:
- R. L. Graham and H. O. Pollak, *On Embedding Graphs in Squashed Cubes* (1972),
  [§5(i), equation (7) and its corollary, p. 105](https://mathweb.ucsd.edu/~ronspubs/72_02_squashed.pdf#page=7),
  for the complete-graph equality and its interpretation as an edge-disjoint biclique decomposition.
- S. M. Cioabă, A. Kündgen and J. Verstraëte, *On decompositions of complete hypergraphs*,
  [§1, p. 2 of the authors’ copy](https://www.math.ucsd.edu/~jverstra/AGP_JCTA3.pdf#page=2),
  for the modern statement in terms of the minimum number of bicliques. The proof by a rational
  linear map is given here, not taken from either source. -/
public theorem isLeast_bicliquePartition_complete (V : Type*) [Fintype V] [Nonempty V] :
    IsLeast {m : ℕ | ∃ L R : Fin m → Finset V, (⊤ : SimpleGraph V).IsBicliquePartition L R}
      (Fintype.card V - 1) := by
  have hn := Fintype.card_pos (α := V)
  have eq : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
  refine ⟨star_partition (Fintype.equivFinOfCardEq eq), ?_⟩
  rintro m ⟨L, R, h⟩
  have hl := h.cliqueNum_le
  simp only [cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin] at hl
  omega

end SimpleGraph
