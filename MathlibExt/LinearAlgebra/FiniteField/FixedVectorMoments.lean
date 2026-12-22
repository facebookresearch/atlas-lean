/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# Moments of the number of fixed vectors in a finite general linear group

A tuple of vectors is specified by the linear map sending the standard basis to the tuple.
Two such maps differ by an automorphism of the target exactly when their kernels coincide.
Burnside's lemma therefore turns a fixed-vector moment into a count of relation spaces.
-/

namespace Matrix.FixedVectorMoments

open Module LinearMap MulAction

private abbrev V (K : Type*) (n : ℕ) := Fin n → K

section Orbits

variable {K E W : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
  [FiniteDimensional K E] [FiniteDimensional K W]

local instance postAction : MulAction (W ≃ₗ[K] W) (E →ₗ[K] W) where
  smul g f := g.toLinearMap.comp f
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

omit [FiniteDimensional K W] in
/-- An isomorphism of the two image subspaces extends to an automorphism of the ambient space. -/
private theorem same_orbit (f g : E →ₗ[K] W) :
    orbitRel (W ≃ₗ[K] W) (E →ₗ[K] W) f g ↔ f.ker = g.ker := by
  change (∃ h : W ≃ₗ[K] W, h.toLinearMap.comp g = f) ↔ _
  constructor
  · rintro ⟨h,rfl⟩; exact ker_comp_of_ker_eq_bot g h.ker
  · intro hk
    let a := (g.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hk.symm)).trans
      f.quotKerEquivRange
    obtain ⟨h,hh⟩ := Submodule.exists_linearEquiv_restrict_eq a
    refine ⟨h, LinearMap.ext fun x => ?_⟩
    have ht := (hh ⟨g x, mem_range_self g x⟩).symm
    simpa [a, LinearMap.comp_apply] using ht

private abbrev Allowed (K E W : Type*) [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup W] [Module K W] := {S : Submodule K E // finrank K (E ⧸ S) ≤ finrank K W}

/-- Every relation space of admissible codimension is realized by embedding its quotient. -/
private noncomputable def orbitEquiv :
    orbitRel.Quotient (W ≃ₗ[K] W) (E →ₗ[K] W) ≃ Allowed K E W := by
  let rel (f : E →ₗ[K] W) : Allowed K E W :=
    ⟨f.ker, f.quotKerEquivRange.finrank_eq.trans_le f.range.finrank_le⟩
  let φ := Quotient.lift rel (fun f g h => Subtype.ext ((same_orbit f g).mp h))
  refine Equiv.ofBijective φ ⟨?_,?_⟩
  · intro a b; induction a using Quotient.inductionOn with | _ f =>
      induction b using Quotient.inductionOn with | _ g =>
        intro h; exact Quotient.sound ((same_orbit f g).mpr (congrArg Subtype.val h))
  · rintro ⟨S,hS⟩
    obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp hS
    refine ⟨⟦i.comp S.mkQ⟧, Subtype.ext ?_⟩
    change ker (i.comp S.mkQ) = S
    rw [ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr hi), Submodule.ker_mkQ]

private noncomputable def fixedMaps (j : ℕ) (g : W ≃ₗ[K] W) :
    fixedBy (V K j →ₗ[K] W) g ≃ (Fin j → {v : W // g v = v}) := by
  let b := Pi.basisFun K (Fin j)
  refine {
    toFun := fun f i => ⟨f.val (b i), DFunLike.congr_fun f.prop (b i)⟩
    invFun := fun t => ⟨b.constr K (fun i => (t i).val), ?_⟩
    left_inv := fun f => Subtype.ext (b.constr_self K f.val)
    right_inv := fun t => funext fun i => Subtype.ext (b.constr_basis ..) }
  apply b.ext; intro i
  change g (b.constr K _ (b i)) = b.constr K _ (b i)
  simp only [Basis.constr_basis]; exact (t i).prop

private theorem count_allowed (K : Type*) [Field K] [Finite K] (n j : ℕ) :
    Nat.card (Allowed K (V K j) (V K n)) = ∑ k ∈ Finset.range (min n j + 1),
      MathlibExt.gaussBinom (Nat.card K) j k := by
  classical
  let E := V K j
  let D := Dual K E
  let a : Submodule K E ≃ Submodule K D :=
    (Subspace.orderIsoFiniteDimensional (K := K) (V := E)).toEquiv.trans OrderDual.toDual.symm
  have hd : finrank K D = j := by
    rw [show finrank K D = finrank K E from Module.finrank_linearMap_self K K E]; simp [E,V]
  have hr : Nat.card (Allowed K E (V K n)) = Nat.card {T : Submodule K D // finrank K T ≤ n} := by
    apply Nat.card_congr (a.subtypeEquiv _)
    intro S; change finrank K (E ⧸ S) ≤ finrank K (V K n) ↔ finrank K S.dualAnnihilator ≤ n
    rw [(Subspace.quotEquivAnnihilator S).finrank_eq]; simp [V]
  rw [hr]
  let d (T : {T : Submodule K D // finrank K T ≤ n}) : Fin (min n j + 1) :=
    ⟨finrank K T.val, Nat.lt_succ_of_le (le_min T.prop (T.val.finrank_le.trans hd.le))⟩
  let _ : Finite D := Module.finite_of_finite K
  let e : {T : Submodule K D // finrank K T ≤ n} ≃
      Σ k : Fin (min n j + 1), {T : Submodule K D // finrank K T = k.val} := {
    toFun := fun T => ⟨d T, T.val, rfl⟩
    invFun := fun x => ⟨x.2.val,
      x.2.prop.le.trans ((Nat.le_of_lt_succ x.1.isLt).trans (min_le_left _ _))⟩
    left_inv := fun _ => rfl
    right_inv := fun ⟨⟨k,hk⟩,⟨T,hT⟩⟩ => by change finrank K T = k at hT; subst k; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [Submodule.card_submodule_finrank_eq_gaussBinom, hd]
  exact Fin.sum_univ_eq_sum_range _ _

private theorem moment (K : Type*) [Field K] [Fintype K] [DecidableEq K] (n j : ℕ) :
    (∑ A : Matrix.GeneralLinearGroup (Fin n) K,
      Nat.card {v : V K n // A.val *ᵥ v = v} ^ j) =
      Nat.card (Matrix.GeneralLinearGroup (Fin n) K) * ∑ k ∈ Finset.range (min n j + 1),
        MathlibExt.gaussBinom (Nat.card K) j k := by
  classical
  let G := V K n ≃ₗ[K] V K n
  let X := V K j →ₗ[K] V K n
  let _ : Finite G := Finite.of_injective (fun g : G => (g : V K n → V K n)) DFunLike.coe_injective
  let _ := Fintype.ofFinite G
  let _ : Finite X := Module.finite_of_finite K
  let _ := Fintype.ofFinite X
  let _ (g : G) := Fintype.ofFinite (fixedBy X g)
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  let e : Matrix.GeneralLinearGroup (Fin n) K ≃ G :=
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)).toEquiv
  let c (g : G) := Nat.card {v : V K n // g v = v} ^ j
  change ∑ A, c (e A) = _
  rw [e.sum_comp c, Nat.card_congr e, ← count_allowed,
    ← Nat.card_congr (orbitEquiv (W := V K n)), mul_comm]
  have h (g : G) : c g = Fintype.card (fixedBy X g) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (fixedMaps j g), Nat.card_fun, Nat.card_fin]
  simp_rw [h]
  simpa only [Nat.card_eq_fintype_card] using sum_card_fixedBy_eq_card_orbits_mul_card_group G X

end Orbits
end Matrix.FixedVectorMoments

namespace Matrix.GeneralLinearGroup

/-- **Moments of the number of fixed vectors.** For a uniformly random invertible $n\times n$
matrix over a finite field of order $q$, let $Z$ be the number of vectors it fixes, including
zero. For every $j\ge0$, the expected value of $Z^j$ is the sum of the Gaussian coefficients
$\binom{j}{k}_q$ for $0\le k\le\min(n,j)$. In particular, when $n\ge j$ this counts all
subspaces of a $j$-dimensional vector space. The equality below clears the group order.

Source: J. Fulman and D. Stanton, *On the Distribution of the Number of Fixed Vectors for the
Finite Classical Groups*, Annals of Combinatorics 20 (2016), no. 4, 755–773,
[DOI](https://doi.org/10.1007/s00026-016-0336-7), read in
[arXiv:1505.06383v1](https://arxiv.org/pdf/1505.06383v1#page=9), §4, Theorem 4.1, p. 9.
The theorem states the stable range $n\ge j$; its proof explicitly displays the sum through
$\min(n,j)$ before taking that specialization. After Remark 4.2 (pp. 9–10), Fulman and Stanton
attribute the tuple-orbit proof to Fulman’s 1997 thesis [F0]. -/
public theorem sum_pow_natCard_fixedVectors (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n j : ℕ) :
    (∑ A : Matrix.GeneralLinearGroup (Fin n) K,
      Nat.card {v : Fin n → K // A.val *ᵥ v = v} ^ j) =
      Nat.card (Matrix.GeneralLinearGroup (Fin n) K) * ∑ k ∈ Finset.range (min n j + 1),
        MathlibExt.gaussBinom (Nat.card K) j k := FixedVectorMoments.moment K n j

end Matrix.GeneralLinearGroup
