/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorAlgebra.JamesSubset
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Detecting the finite-stage exterior subset sums in basis coordinates

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  proof of Proposition 3.22, pp. 224–225. Page numbers here are those of that edition.
-/

public noncomputable section

open scoped BigOperators
namespace AlgebraicTopology.JamesSubset

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
variable (b : Module.Basis I R M)

private lemma sublists_map {α β : Type*} (f : α → β) (l : List α) (k : ℕ) :
    (l.map f).sublistsLen k = (l.sublistsLen k).map (List.map f) := by
  induction l generalizing k with
  | nil => cases k <;> simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k => simp [List.sublistsLen_succ_cons, ih, List.map_map, Function.comp_def]

private def letter (i : I) := ExteriorAlgebra.ι R (b i)

private lemma word_basis (l : List I) (hl : l.Pairwise (· < ·)) :
    (l.map (letter b)).prod = b.ExteriorAlgebra l.toFinset := by
  classical
  have hc : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl.nodup
  have hm : StrictMono l.get := fun i j hij => (List.pairwise_iff_get.mp hl) i j hij
  have he := Finset.orderEmbOfFin_unique (f := l.get) hc (fun i =>
    List.mem_toFinset.mpr (l.get_mem i)) hm
  rw [ExteriorAlgebra.basis_apply_ofCard b hc, ExteriorAlgebra.ιMulti_family,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, ExteriorAlgebra.ιMulti_apply]
  change (l.map (letter b)).prod =
    (List.ofFn (fun i => letter b (l.toFinset.orderEmbOfFin hc i))).prod
  rw [← he]; change _ = (List.ofFn ((letter b) ∘ l.get)).prod
  rw [← List.map_ofFn, List.ofFn_get]

/-- **Exterior subset sums in the ordered monomial basis.**
Let $S$ be a finite subset of the linearly ordered indices of a basis $b$ over a commutative
ring. In the exterior algebra form $E_k$ from the entries $b_s$ in increasing order on $S$.
It is the sum of the exterior basis vectors indexed by the $k$-element subsets of $S$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Proposition 3.22, pp. 224–225, for the increasing-subset
formula on the integral exterior generators of the product of odd spheres. Its expression
in the exterior basis over a commutative ring is derived here. -/
theorem subsetSum_exterior_basis (S : Finset I) (k : ℕ) :
    subsetSum (S.sort.map (fun i => ExteriorAlgebra.ι R (b i))) k =
      ∑ t ∈ S.powersetCard k, b.ExteriorAlgebra t := by
  classical
  let l := S.sort
  have hl : (l : Multiset I) = S.val := S.sort_eq _
  have hR : ∑ t ∈ S.powersetCard k, b.ExteriorAlgebra t =
      ((l.sublistsLen k).map (fun t => b.ExteriorAlgebra t.toFinset)).sum := by
    calc
      _ = (((S.powersetCard k).val.map (fun t => t.val)).map
            (fun t => b.ExteriorAlgebra t.toFinset)).sum := by
        simp only [Multiset.map_map, Function.comp_def, Finset.val_toFinset]; rfl
      _ = _ := by
        rw [Finset.map_val_val_powersetCard, ← hl, Multiset.powersetCard_coe]
        simp only [Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def,
          List.toFinset_coe]
  rw [hR]; change subsetSum (l.map (letter b)) k = _
  unfold subsetSum; rw [sublists_map, List.map_map]; congr 1; apply List.map_congr_left
  intro w hw; exact word_basis b w (S.sortedLT_sort.pairwise.sublist (List.mem_sublistsLen.mp hw).1)

/-- **Independent exterior subset sums through the last stage degree.**
Let $S$ be a finite subset of a linearly ordered basis over a commutative ring. In the
exterior algebra, the ordered subset sums $E_0,\ldots,E_{|S|}$ on these basis vectors are
linearly independent over the coefficient ring, including when $S$ is empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Proposition 3.22, pp. 224–225, for the integral pullback
expressions in distinct degrees. The basis-coordinate independence statement is derived here. -/
theorem linearIndependent_exterior (S : Finset I) :
    LinearIndependent R (fun k : Fin (S.card + 1) =>
      subsetSum (S.sort.map (fun i => ExteriorAlgebra.ι R (b i))) k.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr; intro c h i
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq (s := S) (show i.val ≤ S.card by omega)
  let coord := b.ExteriorAlgebra.coord t
  have ev (k : Fin (S.card + 1)) : coord (subsetSum (S.sort.map
      (fun i => ExteriorAlgebra.ι R (b i))) k.val) = if k = i then 1 else 0 := by
    rw [subsetSum_exterior_basis, map_sum]; simp [coord, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, Finset.mem_powersetCard, ht, hcard, Fin.ext_iff,
      eq_comm]
  have h' := congrArg coord h
  simpa [map_sum, map_smul, ev] using h'

end AlgebraicTopology.JamesSubset
