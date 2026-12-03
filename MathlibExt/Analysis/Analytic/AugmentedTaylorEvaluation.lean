/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Analytic.MvTaylorSeries
public import MathlibExt.RingTheory.AugmentedWeilAlgebra.Basic
public import MathlibExt.RingTheory.MvPolynomial.TruncatedTotalDegree
public import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# Analytic Taylor evaluation in augmented algebras

Let `𝕜` be a complete nontrivially normed field of characteristic zero and `σ` a finite type.

* `MvPolynomial.TruncatedTotalDegree.taylor x k`: the algebra map
  `analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x →ₐ[𝕜] TruncatedTotalDegree σ 𝕜 k` sending a function to the
  class of its Taylor polynomial `∑ m ∈ Finset.range (k + 1), mvTaylorTerm m f x`. It is
  `MvPowerSeries.truncTotalAlgHom` after the Taylor series `mvTaylorSeriesAlgHom x`; it preserves
  the augmentations and is compatible with the order-change maps.
* `AlgHom.analyticTaylorEval ε hε w`: for a commutative `𝕜`-algebra `A`, an algebra map
  `ε : A →ₐ[𝕜] 𝕜` with `RingHom.ker ε ^ (k + 1) = ⊥` and a family `w : σ → A`, the algebra map from
  the functions analytic at `fun i ↦ ε (w i)` to `A` that substitutes the displacements
  `w i - algebraMap 𝕜 A (ε (w i))` into the Taylor polynomial of order `k`. It sends the coordinate
  functions to the `w i`, followed by `ε` it is evaluation at `fun i ↦ ε (w i)`, it does not depend
  on the bound `k`, and it commutes with algebra maps preserving the augmentations.
* `AugmentedWeilAlgebra.analyticTaylorEval W w`: the same evaluation in an augmented Weil algebra,
  natural in its morphisms.
-/

@[expose] public section

noncomputable section

open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
  {σ : Type*} [Fintype σ]

namespace MvPolynomial.TruncatedTotalDegree

variable (x : σ → 𝕜) (k : ℕ)

/-- The Taylor map of order `k` at `x`: the algebra map
`analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x →ₐ[𝕜] TruncatedTotalDegree σ 𝕜 k` given by
`MvPowerSeries.truncTotalAlgHom σ 𝕜 (k + 1)` after `mvTaylorSeriesAlgHom x`; it sends `f` to the
class of `MvPowerSeries.truncTotal (k + 1) (mvTaylorSeries f x)`. -/
def taylor : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x →ₐ[𝕜] TruncatedTotalDegree σ 𝕜 k :=
  ((MvPowerSeries.truncTotalAlgHom σ 𝕜 (k + 1)).restrictScalars 𝕜).comp (mvTaylorSeriesAlgHom x)

variable {x k}

/-- `taylor x k f` is the class of the Taylor polynomial
`∑ m ∈ Finset.range (k + 1), mvTaylorTerm m f x`. -/
theorem taylor_apply (f : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x) :
    taylor x k f = mk k (∑ m ∈ Finset.range (k + 1), mvTaylorTerm m f x) := by
  rw [← truncTotal_mvTaylorSeries]
  rfl

/-- The Taylor map preserves the augmentations: `augmentation (taylor x k f) = f x`. -/
@[simp]
theorem augmentation_taylor (f : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x) :
    augmentation (taylor x k f) = (f : (σ → 𝕜) → 𝕜) x := by
  change augmentation (mk k (MvPowerSeries.truncTotal (k + 1) (mvTaylorSeries f x))) = _
  rw [augmentation_mk, MvPowerSeries.constantCoeff_truncTotal_eq_ite]
  simp

/-- The Taylor map sends the coordinate function `fun y ↦ y i` to `algebraMap 𝕜 _ (x i) + X i`. -/
@[simp]
theorem taylor_coord (i : σ) :
    taylor x k ⟨fun y : σ → 𝕜 ↦ y i,
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : σ ↦ 𝕜) i).analyticAt x⟩ =
      algebraMap 𝕜 _ (x i) + X i := by
  change mk k (MvPowerSeries.truncTotal (k + 1) (mvTaylorSeries (fun y : σ → 𝕜 ↦ y i) x)) = _
  rw [mvTaylorSeries_apply_coord, ← coe_C, ← coe_X, ← coe_add, mk_truncTotal_coe, map_add,
    mk_X, ← algebraMap_eq, AlgHom.commutes]

/-- The Taylor maps are compatible with the order-change maps: for `k ≤ l`,
`(truncate h).comp (taylor x l) = taylor x k`. -/
@[simp]
theorem truncate_comp_taylor {l : ℕ} (h : k ≤ l) :
    (truncate h).comp (taylor x l) = taylor x k := by
  ext f
  rw [AlgHom.comp_apply, taylor_apply, taylor_apply, truncate_mk, mk_eq_mk_iff]
  intro d hd
  rw [← truncTotal_mvTaylorSeries, ← truncTotal_mvTaylorSeries,
    MvPowerSeries.coeff_truncTotal _ (by omega), MvPowerSeries.coeff_truncTotal _ (by omega)]

/-- The Taylor map depends only on germs: if `f = g` near `x`, then
`taylor x k f = taylor x k g`. -/
theorem taylor_congr {f g : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x}
    (h : (f : (σ → 𝕜) → 𝕜) =ᶠ[𝓝 x] g) : taylor x k f = taylor x k g := by
  rw [taylor_apply, taylor_apply]
  simp_rw [mvTaylorTerm_congr h]

end MvPolynomial.TruncatedTotalDegree

open MvPolynomial MvPolynomial.TruncatedTotalDegree

namespace AlgHom

variable {A : Type*} [CommRing A] [Algebra 𝕜 A]

omit [CompleteSpace 𝕜] [CharZero 𝕜] [Fintype σ] in
/-- For an algebra map `ε : A →ₐ[𝕜] 𝕜` with `RingHom.ker ε ^ (k + 1) = ⊥` and `w : σ → A`, every
displacement `w i - algebraMap 𝕜 A (ε (w i))` lies in `RingHom.ker ε`, so these displacements
generate an ideal with vanishing `(k + 1)`-st power. -/
theorem span_range_sub_algebraMap_pow_succ (ε : A →ₐ[𝕜] 𝕜) {k : ℕ}
    (hε : RingHom.ker ε ^ (k + 1) = ⊥) (w : σ → A) :
    Ideal.span (Set.range fun i ↦ w i - algebraMap 𝕜 A (ε (w i))) ^ (k + 1) = ⊥ :=
  span_range_pow_eq_bot_of_forall_mem _ hε _ fun i ↦ by simp

/-- Analytic Taylor evaluation at `w : σ → A`, for an algebra map `ε : A →ₐ[𝕜] 𝕜` with
`RingHom.ker ε ^ (k + 1) = ⊥`: the algebra map
`analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 (fun i ↦ ε (w i)) →ₐ[𝕜] A` that is `TruncatedTotalDegree.lift`
of the displacements `fun i ↦ w i - algebraMap 𝕜 A (ε (w i))` after
`TruncatedTotalDegree.taylor (fun i ↦ ε (w i)) k`. -/
def analyticTaylorEval (ε : A →ₐ[𝕜] 𝕜) {k : ℕ} (hε : RingHom.ker ε ^ (k + 1) = ⊥)
    (w : σ → A) : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 (fun i ↦ ε (w i)) →ₐ[𝕜] A :=
  (lift (fun i ↦ w i - algebraMap 𝕜 A (ε (w i)))
    (span_range_sub_algebraMap_pow_succ ε hε w)).comp (taylor (fun i ↦ ε (w i)) k)

variable (ε : A →ₐ[𝕜] 𝕜) {k : ℕ} (hε : RingHom.ker ε ^ (k + 1) = ⊥) (w : σ → A)

/-- `ε.analyticTaylorEval hε w f` substitutes the displacements
`w i - algebraMap 𝕜 A (ε (w i))` into the Taylor polynomial of order `k` of `f` at
`fun i ↦ ε (w i)`. -/
theorem analyticTaylorEval_apply (f : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 (fun i ↦ ε (w i))) :
    ε.analyticTaylorEval hε w f = aeval (fun i ↦ w i - algebraMap 𝕜 A (ε (w i)))
      (∑ m ∈ Finset.range (k + 1), mvTaylorTerm m f fun i ↦ ε (w i)) := by
  rw [analyticTaylorEval, AlgHom.comp_apply, taylor_apply, lift_mk]

/-- The Taylor formula for `ε.analyticTaylorEval hε w f`: with `x = fun i ↦ ε (w i)`, it is the
sum over `m ≤ k` and `u : Fin m → σ` of
`algebraMap 𝕜 A ((m !)⁻¹ * iteratedFDeriv 𝕜 m f x (fun j ↦ Pi.basisFun 𝕜 σ (u j)))` times
`∏ j, (w (u j) - algebraMap 𝕜 A (x (u j)))`. -/
theorem analyticTaylorEval_eq_sum (f : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 (fun i ↦ ε (w i))) :
    ε.analyticTaylorEval hε w f =
      ∑ m ∈ Finset.range (k + 1), ∑ u : Fin m → σ,
        algebraMap 𝕜 A ((m.factorial : 𝕜)⁻¹ *
            iteratedFDeriv 𝕜 m f (fun i ↦ ε (w i)) fun j ↦ Pi.basisFun 𝕜 σ (u j)) *
          ∏ j, (w (u j) - algebraMap 𝕜 A (ε (w (u j)))) := by
  rw [analyticTaylorEval_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mvTaylorTerm, MultilinearMap.diagonalMvPolynomial, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, map_mul, aeval_C, map_prod]
  simp

/-- `ε.analyticTaylorEval hε w` sends the coordinate function `fun y ↦ y i` to `w i`. -/
@[simp]
theorem analyticTaylorEval_coord (i : σ) :
    ε.analyticTaylorEval hε w ⟨fun y : σ → 𝕜 ↦ y i,
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : σ ↦ 𝕜) i).analyticAt _⟩ = w i := by
  rw [analyticTaylorEval, AlgHom.comp_apply, taylor_coord, map_add, AlgHom.commutes, lift_X]
  abel

/-- Followed by `ε`, analytic Taylor evaluation is evaluation at `fun i ↦ ε (w i)`:
`ε (ε.analyticTaylorEval hε w f) = f (fun i ↦ ε (w i))`. -/
@[simp]
theorem apply_analyticTaylorEval (f : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 (fun i ↦ ε (w i))) :
    ε (ε.analyticTaylorEval hε w f) = (f : (σ → 𝕜) → 𝕜) fun i ↦ ε (w i) := by
  have h : ε.comp (lift (R := 𝕜) (k := k) (fun i ↦ w i - algebraMap 𝕜 A (ε (w i)))
      (span_range_sub_algebraMap_pow_succ ε hε w)) = augmentation :=
    algHom_ext fun i ↦ by simp
  rw [analyticTaylorEval, AlgHom.comp_apply, ← AlgHom.comp_apply ε, h, augmentation_taylor]

/-- Analytic Taylor evaluation does not depend on the bound: for `k ≤ l` and
`RingHom.ker ε ^ (l + 1) = ⊥`, the evaluations with bounds `l` and `k` agree. -/
theorem analyticTaylorEval_eq_of_le {l : ℕ} (hkl : k ≤ l) (hl : RingHom.ker ε ^ (l + 1) = ⊥) :
    ε.analyticTaylorEval hl w = ε.analyticTaylorEval hε w := by
  rw [analyticTaylorEval, analyticTaylorEval, ← truncate_comp_taylor hkl, ← AlgHom.comp_assoc,
    lift_comp_truncate]

/-- Analytic Taylor evaluation depends only on germs: if `f = g` near `fun i ↦ ε (w i)`, then
`ε.analyticTaylorEval hε w f = ε.analyticTaylorEval hε w g`. -/
theorem analyticTaylorEval_congr {f g : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 (fun i ↦ ε (w i))}
    (h : (f : (σ → 𝕜) → 𝕜) =ᶠ[𝓝 fun i ↦ ε (w i)] g) :
    ε.analyticTaylorEval hε w f = ε.analyticTaylorEval hε w g := by
  rw [analyticTaylorEval, AlgHom.comp_apply, AlgHom.comp_apply, taylor_congr h]

/-- Analytic Taylor evaluation commutes with algebra maps preserving the augmentations: for
`φ : A →ₐ[𝕜] B` with `ε' (φ a) = ε a`, `φ (ε.analyticTaylorEval hε w f)` is the evaluation of `f`
at `fun i ↦ φ (w i)` for `ε'` (with any bound `l` such that `RingHom.ker ε' ^ (l + 1) = ⊥`). -/
theorem map_analyticTaylorEval {B : Type*} [CommRing B] [Algebra 𝕜 B] (ε' : B →ₐ[𝕜] 𝕜) {l : ℕ}
    (hε' : RingHom.ker ε' ^ (l + 1) = ⊥) (φ : A →ₐ[𝕜] B) (hφ : ∀ a, ε' (φ a) = ε a)
    (f : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 (fun i ↦ ε (w i))) :
    φ (ε.analyticTaylorEval hε w f) =
      ε'.analyticTaylorEval hε' (fun i ↦ φ (w i)) ⟨f, by simpa only [hφ] using f.2⟩ := by
  have hk : RingHom.ker ε ^ (max k l + 1) = ⊥ :=
    le_bot_iff.mp (hε ▸ Ideal.pow_le_pow_right (by omega))
  have hl : RingHom.ker ε' ^ (max k l + 1) = ⊥ :=
    le_bot_iff.mp (hε' ▸ Ideal.pow_le_pow_right (by omega))
  rw [← ε.analyticTaylorEval_eq_of_le hε w (le_max_left k l) hk,
    ← ε'.analyticTaylorEval_eq_of_le hε' _ (le_max_right k l) hl, analyticTaylorEval_apply,
    analyticTaylorEval_apply, ← AlgHom.comp_apply, comp_aeval]
  simp only [map_sub, AlgHom.commutes, hφ]

end AlgHom

namespace AugmentedWeilAlgebra

open CategoryTheory

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

/-- Analytic Taylor evaluation in an augmented Weil algebra `W` at `w : σ → W.carrier`:
`W.augmentation.analyticTaylorEval W.augmentationKernel_pow_succ w`, defined on the functions
analytic at `fun i ↦ W.augmentation (w i)`. -/
def analyticTaylorEval (W : AugmentedWeilAlgebra.{u} 𝕜) (w : σ → W.carrier) :
    analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 (fun i ↦ W.augmentation (w i)) →ₐ[𝕜] W.carrier :=
  W.augmentation.analyticTaylorEval W.augmentationKernel_pow_succ w

/-- Analytic Taylor evaluation is natural in morphisms of augmented Weil algebras: for
`g : W ⟶ W'`, the algebra map of `g` sends `W.analyticTaylorEval w f` to the evaluation of `f` in
`W'` at `fun i ↦ (forgetToCommAlgCat.map g).hom (w i)`. -/
theorem map_analyticTaylorEval {W W' : AugmentedWeilAlgebra.{u} 𝕜} (g : W ⟶ W')
    (w : σ → W.carrier)
    (f : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 (fun i ↦ W.augmentation (w i))) :
    (forgetToCommAlgCat.map g).hom (W.analyticTaylorEval w f) =
      W'.analyticTaylorEval (fun i ↦ (forgetToCommAlgCat.map g).hom (w i))
        ⟨f, by
          have h : (fun i ↦ W'.augmentation ((forgetToCommAlgCat.map g).hom (w i))) =
              fun i ↦ W.augmentation (w i) :=
            funext fun i ↦ DFunLike.congr_fun (augmentation_comm g) (w i)
          rw [h]
          exact f.2⟩ :=
  W.augmentation.map_analyticTaylorEval _ w W'.augmentation W'.augmentationKernel_pow_succ
    (forgetToCommAlgCat.map g).hom (fun a ↦ DFunLike.congr_fun (augmentation_comm g) a) f

end AugmentedWeilAlgebra
