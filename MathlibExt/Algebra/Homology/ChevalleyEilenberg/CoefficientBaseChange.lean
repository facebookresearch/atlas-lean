/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientComplex
public import MathlibExt.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.Algebra.Lie.BaseChange

/-!
# Scalar extension of Chevalley–Eilenberg coefficient chains

Let `R → S` be a homomorphism of commutative rings, let `L` be an `R`-Lie algebra,
and let `M` be a compatible left Lie module. In every degree, scalar extension of
`Λ_R^n L ⊗_R M` identifies with `Λ_S^n(S ⊗_R L) ⊗_S(S ⊗_R M)`. The identification
uses the canonical exterior-power comparison and the tensor-product associativity
and balancing equivalences. It commutes with the actual coefficient differential
and with coefficient morphisms.

The degree-one boundary retains the left-coefficient sign `−[x,m]`. The ring,
Lie-carrier, and coefficient universes are independent. These are comparisons of
chain objects and differentials; no assertion about scalar extension of homology
is needed. No freeness, projectivity, or flatness hypothesis enters the construction.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w z z'

namespace ChevalleyEilenberg

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
section Objects

variable (L : Type w) [AddCommGroup L] [Module R L]
variable (M : Type z) [AddCommGroup M] [Module R M]

/-- For a commutative-ring extension `R → S`, an `R`-module `L`, an `R`-module
`M`, and `n ≥ 0`, the canonical `S`-linear identification of scalar-extended degree
`n` coefficient chains with the coefficient chains of the scalar-extended modules. -/
def coefficientBaseChangeEquiv (n : ℕ) :
    S ⊗[R] ((⋀[R]^n L) ⊗[R] M) ≃ₗ[S]
      (⋀[S]^n (S ⊗[R] L)) ⊗[S] (S ⊗[R] M) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R S (⋀[R]^n L) M).trans
    (TensorProduct.congr (exteriorPower.baseChangeEquiv R S L n)
      (LinearEquiv.refl S (S ⊗[R] M)))

/-- The degree comparison sends `s ⊗ (a ⊗ m)` to the exterior scalar-extension
image of `s ⊗ a`, tensored with `1 ⊗ m`. -/
@[simp]
theorem coefficientBaseChangeEquiv_tmul (n : ℕ) (s : S) (a : ⋀[R]^n L) (m : M) :
    coefficientBaseChangeEquiv R S L M n (s ⊗ₜ[R] (a ⊗ₜ[R] m)) =
      exteriorPower.baseChangeEquiv R S L n (s ⊗ₜ[R] a) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m) := by
  simp only [coefficientBaseChangeEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]

/-- On an ordered exterior word the comparison inserts `1` into each Lie
generator and the coefficient, and retains the exterior scalar `s`. -/
@[simp]
theorem coefficientBaseChangeEquiv_tmul_ιMulti
    (n : ℕ) (s : S) (a : Fin n → L) (m : M) :
    coefficientBaseChangeEquiv R S L M n
        (s ⊗ₜ[R] (exteriorPower.ιMulti R n a ⊗ₜ[R] m)) =
      (s • exteriorPower.ιMulti S n (fun i => (1 : S) ⊗ₜ[R] a i)) ⊗ₜ[S]
        ((1 : S) ⊗ₜ[R] m) := by
  rw [coefficientBaseChangeEquiv_tmul, exteriorPower.baseChangeEquiv_apply_tmul_ιMulti]

/-- The inverse comparison recovers the scalar-extended coefficient word;
it does not select a basis or representatives of the scalar extension. -/
@[simp]
theorem coefficientBaseChangeEquiv_symm_word
    (n : ℕ) (s : S) (a : Fin n → L) (m : M) :
    (coefficientBaseChangeEquiv R S L M n).symm
        ((s • exteriorPower.ιMulti S n (fun i => (1 : S) ⊗ₜ[R] a i)) ⊗ₜ[S]
          ((1 : S) ⊗ₜ[R] m)) =
      s ⊗ₜ[R] (exteriorPower.ιMulti R n a ⊗ₜ[R] m) := by
  rw [← coefficientBaseChangeEquiv_tmul_ιMulti R S L M n s a m]
  exact (coefficientBaseChangeEquiv R S L M n).symm_apply_apply _

variable {N : Type z'} [AddCommGroup N] [Module R N]

/-- The degree comparison is natural for every `R`-linear coefficient map
`f : M → N`: `E_N ∘ baseChange(id ⊗ f) = (id ⊗ baseChange(f)) ∘ E_M`.
This object-level naturality does not require a Lie action on either coefficient. -/
theorem coefficientBaseChangeEquiv_naturality (f : M →ₗ[R] N) (n : ℕ) :
    (coefficientBaseChangeEquiv R S L N n).toLinearMap.comp
        ((f.lTensor (⋀[R]^n L)).baseChange S) =
      ((f.baseChange S).lTensor (⋀[S]^n (S ⊗[R] L))).comp
        (coefficientBaseChangeEquiv R S L M n).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.curry_injective
  apply LinearMap.ext
  intro s
  apply TensorProduct.ext'
  intro a m
  change coefficientBaseChangeEquiv R S L N n (s ⊗ₜ[R] (a ⊗ₜ[R] f m)) =
    (f.baseChange S).lTensor (⋀[S]^n (S ⊗[R] L))
      (coefficientBaseChangeEquiv R S L M n (s ⊗ₜ[R] (a ⊗ₜ[R] m)))
  rw [coefficientBaseChangeEquiv_tmul, coefficientBaseChangeEquiv_tmul,
    LinearMap.lTensor_tmul, LinearMap.baseChange_tmul]

end Objects

variable (L : Type w) [LieRing L] [LieAlgebra R L]
variable (M : Type z) [AddCommGroup M] [Module R M]

private theorem bracketBoundary_baseChange_word (n : ℕ) (a : Fin (n + 1) → L) :
    exteriorPower.baseChangeEquiv R S L n ((1 : S) ⊗ₜ[R] bracketBoundary R L n a) =
      bracketBoundary S (S ⊗[R] L) n (fun i => (1 : S) ⊗ₜ[R] a i) := by
  cases n with
  | zero => simp only [bracketBoundary, TensorProduct.tmul_zero, map_zero]
  | succ n =>
      simp only [bracketBoundary, TensorProduct.tmul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      let t : R := (-1 : R) ^ (i.val + j.val + 1)
      let b : Fin (n + 1) → L := Matrix.vecCons ⁅a i.castSucc, a j.succ⁆
        (j.removeNth (i.castSucc.removeNth a))
      have hscalar : (1 : S) ⊗ₜ[R] (t • exteriorPower.ιMulti R (n + 1) b) =
          algebraMap R S t • ((1 : S) ⊗ₜ[R] exteriorPower.ιMulti R (n + 1) b) := by
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S t]
      have hword : (fun k => (1 : S) ⊗ₜ[R] b k) =
          Matrix.vecCons ⁅(1 : S) ⊗ₜ[R] a i.castSucc, (1 : S) ⊗ₜ[R] a j.succ⁆
            (j.removeNth (i.castSucc.removeNth fun k => (1 : S) ⊗ₜ[R] a k)) := by
        funext k
        refine Fin.cases ?_ (fun k => ?_) k
        · simp only [b, Matrix.cons_val_zero, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
        · rfl
      change exteriorPower.baseChangeEquiv R S L (n + 1)
          ((1 : S) ⊗ₜ[R] (t • exteriorPower.ιMulti R (n + 1) b)) = _
      rw [hscalar, map_smul, exteriorPower.baseChangeEquiv_apply_tmul_ιMulti, one_smul,
        hword]
      simp only [t, map_pow, map_neg, map_one]

variable [LieRingModule L M] [LieModule R L M]

private theorem coefficientBaseChange_differential_word
    (n : ℕ) (s : S) (a : Fin (n + 1) → L) (m : M) :
    coefficientBaseChangeEquiv R S L M n
        (s ⊗ₜ[R] coefficientDifferential R L M n
          (exteriorPower.ιMulti R (n + 1) a ⊗ₜ[R] m)) =
      coefficientDifferential S (S ⊗[R] L) (S ⊗[R] M) n
        (coefficientBaseChangeEquiv R S L M (n + 1)
          (s ⊗ₜ[R] (exteriorPower.ιMulti R (n + 1) a ⊗ₜ[R] m))) := by
  have hunit := bracketBoundary_baseChange_word R S L n a
  have hbracket : exteriorPower.baseChangeEquiv R S L n
      (s ⊗ₜ[R] bracketBoundary R L n a) =
        s • bracketBoundary S (S ⊗[R] L) n (fun i => (1 : S) ⊗ₜ[R] a i) := by
    rw [show s ⊗ₜ[R] bracketBoundary R L n a =
        s • ((1 : S) ⊗ₜ[R] bracketBoundary R L n a) by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, hunit]
  rw [coefficientDifferential_apply_ιMulti_tmul,
    TensorProduct.tmul_add, map_add, coefficientBaseChangeEquiv_tmul, hbracket,
    coefficientBaseChangeEquiv_tmul_ιMulti]
  have hright : coefficientDifferential S (S ⊗[R] L) (S ⊗[R] M) n
      ((s • exteriorPower.ιMulti S (n + 1) (fun i => (1 : S) ⊗ₜ[R] a i)) ⊗ₜ[S]
        ((1 : S) ⊗ₜ[R] m)) =
      s • coefficientDifferential S (S ⊗[R] L) (S ⊗[R] M) n
        (exteriorPower.ιMulti S (n + 1) (fun i => (1 : S) ⊗ₜ[R] a i) ⊗ₜ[S]
          ((1 : S) ⊗ₜ[R] m)) :=
    (congrArg (coefficientDifferential S (S ⊗[R] L) (S ⊗[R] M) n)
      (TensorProduct.smul_tmul' s _ _).symm).trans (map_smul _ s _)
  rw [hright, coefficientDifferential_apply_ιMulti_tmul, smul_add]
  apply congrArg₂ (· + ·)
  · exact (TensorProduct.smul_tmul' s _ _).symm
  · simp only [TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    let t : R := (-1 : R) ^ (i.val + 1)
    have hscalar : s ⊗ₜ[R]
        (t • (exteriorPower.ιMulti R n (a ∘ i.succAbove) ⊗ₜ[R] ⁅a i, m⁆)) =
        (algebraMap R S t * s) ⊗ₜ[R]
          (exteriorPower.ιMulti R n (a ∘ i.succAbove) ⊗ₜ[R] ⁅a i, m⁆) := by
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S t,
        TensorProduct.smul_tmul', smul_eq_mul]
    change coefficientBaseChangeEquiv R S L M n
        (s ⊗ₜ[R] (t • (exteriorPower.ιMulti R n (a ∘ i.succAbove) ⊗ₜ[R] ⁅a i, m⁆))) = _
    rw [hscalar, coefficientBaseChangeEquiv_tmul_ιMulti]
    have hremove : (fun j => (1 : S) ⊗ₜ[R] a (i.succAbove j)) =
        (fun j => (1 : S) ⊗ₜ[R] a j) ∘ i.succAbove := by
      funext j
      rfl
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, t, map_pow, map_neg,
      map_one, TensorProduct.smul_tmul', smul_smul, mul_comm, hremove]

/-- For `R → S`, an `R`-Lie algebra `L`, and a compatible left coefficient module
`M`, the canonical degree identifications intertwine the actual coefficient
differentials: `E_n ∘ (δ_R,n ⊗ S) = δ_S,n ∘ E_(n+1)`. The maps have independent
scalar and carrier universes, and no exactness hypothesis on scalar extension. -/
theorem coefficientBaseChangeEquiv_differential (n : ℕ) :
    (coefficientBaseChangeEquiv R S L M n).toLinearMap.comp
        ((coefficientDifferential R L M n).baseChange S) =
      (coefficientDifferential S (S ⊗[R] L) (S ⊗[R] M) n).comp
        (coefficientBaseChangeEquiv R S L M (n + 1)).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.curry_injective
  apply LinearMap.ext
  intro s
  apply TensorProduct.ext'
  intro a m
  let left : (⋀[R]^(n + 1) L) →ₗ[R]
      (⋀[S]^n (S ⊗[R] L)) ⊗[S] (S ⊗[R] M) :=
    (((coefficientBaseChangeEquiv R S L M n).toLinearMap.comp
      ((coefficientDifferential R L M n).baseChange S)).restrictScalars R).comp
        (((TensorProduct.mk R S ((⋀[R]^(n + 1) L) ⊗[R] M)) s).comp
          ((TensorProduct.mk R (⋀[R]^(n + 1) L) M).flip m))
  let right : (⋀[R]^(n + 1) L) →ₗ[R]
      (⋀[S]^n (S ⊗[R] L)) ⊗[S] (S ⊗[R] M) :=
    (((coefficientDifferential S (S ⊗[R] L) (S ⊗[R] M) n).comp
      (coefficientBaseChangeEquiv R S L M (n + 1)).toLinearMap).restrictScalars R).comp
        (((TensorProduct.mk R S ((⋀[R]^(n + 1) L) ⊗[R] M)) s).comp
          ((TensorProduct.mk R (⋀[R]^(n + 1) L) M).flip m))
  have h : left = right := by
    dsimp only [left, right]
    apply exteriorPower.linearMap_ext (R := R) (n := n + 1) (M := L)
      (N := (⋀[S]^n (S ⊗[R] L)) ⊗[S] (S ⊗[R] M))
    apply AlternatingMap.ext
    intro v
    change coefficientBaseChangeEquiv R S L M n
        (s ⊗ₜ[R] coefficientDifferential R L M n
          (exteriorPower.ιMulti R (n + 1) v ⊗ₜ[R] m)) =
      coefficientDifferential S (S ⊗[R] L) (S ⊗[R] M) n
        (coefficientBaseChangeEquiv R S L M (n + 1)
          (s ⊗ₜ[R] (exteriorPower.ιMulti R (n + 1) v ⊗ₜ[R] m)))
    exact coefficientBaseChange_differential_word R S L M n s v m
  change left a = right a
  exact LinearMap.congr_fun h a

/-- The inverse degree maps also intertwine the actual differentials. The
identity is obtained from the forward square and the constructed inverse maps. -/
theorem coefficientBaseChangeEquiv_symm_differential (n : ℕ) :
    (coefficientBaseChangeEquiv R S L M n).symm.toLinearMap.comp
        (coefficientDifferential S (S ⊗[R] L) (S ⊗[R] M) n) =
      ((coefficientDifferential R L M n).baseChange S).comp
        (coefficientBaseChangeEquiv R S L M (n + 1)).symm.toLinearMap := by
  apply LinearMap.ext
  intro p
  change (coefficientBaseChangeEquiv R S L M n).symm
      (coefficientDifferential S (S ⊗[R] L) (S ⊗[R] M) n p) =
    (coefficientDifferential R L M n).baseChange S
      ((coefficientBaseChangeEquiv R S L M (n + 1)).symm p)
  apply (coefficientBaseChangeEquiv R S L M n).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun (coefficientBaseChangeEquiv_differential R S L M n)
    ((coefficientBaseChangeEquiv R S L M (n + 1)).symm p)
  change coefficientBaseChangeEquiv R S L M n
      ((coefficientDifferential R L M n).baseChange S
        ((coefficientBaseChangeEquiv R S L M (n + 1)).symm p)) =
    coefficientDifferential S (S ⊗[R] L) (S ⊗[R] M) n
      (coefficientBaseChangeEquiv R S L M (n + 1)
        ((coefficientBaseChangeEquiv R S L M (n + 1)).symm p)) at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

section LieNaturality

variable {N : Type z'} [AddCommGroup N] [Module R N]

variable [LieRingModule L N] [LieModule R L N]

/-- Scalar extension of the linear map underlying a coefficient Lie morphism
still commutes with the extended action. For `x ∈ S ⊗_R L` and `m ∈ S ⊗_R M`,
`(S ⊗ f)([x,m]) = [x,(S ⊗ f)(m)]`. This compatibility is earned from the native
scalar-extension bracket and the original coefficient morphism. -/
theorem coefficientBaseChange_map_lie (f : M →ₗ⁅R,L⁆ N)
    (x : S ⊗[R] L) (m : S ⊗[R] M) :
    f.toLinearMap.baseChange S ⁅x, m⁆ = ⁅x, f.toLinearMap.baseChange S m⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
      induction m using TensorProduct.inductionOn with
      | tmul t m =>
          simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul,
            LieModuleHom.coe_toLinearMap, f.map_lie]
      | add m n hm hn =>
          simp only [lie_add, map_add, hm, hn]
  | add x y hx hy =>
      calc
        f.toLinearMap.baseChange S ⁅x + y, m⁆ =
            f.toLinearMap.baseChange S (⁅x, m⁆ + ⁅y, m⁆) :=
          congrArg (f.toLinearMap.baseChange S) (add_lie x y m)
        _ = f.toLinearMap.baseChange S ⁅x, m⁆ + f.toLinearMap.baseChange S ⁅y, m⁆ :=
          map_add _ _ _
        _ = ⁅x, f.toLinearMap.baseChange S m⁆ + ⁅y, f.toLinearMap.baseChange S m⁆ :=
          congrArg₂ (· + ·) hx hy
        _ = ⁅x + y, f.toLinearMap.baseChange S m⁆ := (add_lie _ _ _).symm

end LieNaturality

end ChevalleyEilenberg
