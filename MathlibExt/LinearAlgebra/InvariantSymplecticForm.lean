/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm

/-!
# Isometries of some symplectic form over the original field

A reversing similarity pairs reciprocal Jordan blocks of each size. At the two self-reciprocal
labels, the second differences of the shifted power ranks give a further parity obstruction.
We construct the form on an even self-reciprocal chain by antisymmetrizing a perfect pairing,
and combine reciprocal pairs of chains by placing a pairing and its negative transpose in the
two off-diagonal positions.
-/

open Module LinearMap
open LinearMap (BilinForm)
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted
namespace SymplecticIsometry
private abbrev J {K : Type*} [Field K] (s : ℕ) (u : K) := (jordanBlock s u).mulVecLin
private abbrev Isom {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : End K V) (B : BilinForm K V) := ∀ x y, B (A x) (A y) = B x y
private abbrev Has {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (A : End K V) :=
  ∃ B : BilinForm K V, B.IsAlt ∧ B.Nondegenerate ∧ Isom A B
private abbrev Rev {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (A : End K V) :=
  ∃ e : V ≃ₗ[K] V, ∀x, A (e (A x)) = e x
end SymplecticIsometry

namespace SymplecticIsometry

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The quotient by the radical of an alternating form has even dimension. -/
private theorem even_finrank_quot_ker (C : BilinForm K V) (hC : C.IsAlt) :
    Even (finrank K (V ⧸ C.ker)) := by
  let Q : BilinForm K (V ⧸ C.ker) := hC.isRefl.liftQ₂ C C.ker le_rfl
  have hQ : Q.IsAlt := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x => exact hC x
  apply hQ.even_finrank
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hQ.isRefl).mpr
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    intro hx
    apply (Submodule.Quotient.mk_eq_zero C.ker).mpr
    exact LinearMap.ext fun y => hx (Submodule.Quotient.mk y)

/-- For either sign, every even power of the shifted symplectic isometry has even rank. -/
private theorem even_finrank_range_shift_pow {A : End K V} (hA : Has A) (ε : K)
    (hε : ε = 1 ∨ ε = -1) (k : ℕ) :
    Even (finrank K (LinearMap.range ((A - ε • 1) ^ (2 * k)))) := by
  obtain ⟨B, hAlt, hN, hIso⟩ := hA
  let D := A - ε • 1
  have hDA : Commute D A := by
    ext x
    simp [D]
  have hstep (x y : V) : B (D x) (A y) = -ε * B x (D y) := by
    rcases hε with rfl | rfl <;> simp [D, hIso]
    ring
  -- Move k shifts across the form while clearing the k inverse powers of A.
  have hpow (n : ℕ) (x y : V) :
      B ((D ^ n) x) ((A ^ n) y) = (-ε) ^ n * B x ((D ^ n) y) := by
    induction n generalizing x y with
    | zero => simp
    | succ n ih =>
      have hcomm : (D ^ n) (A y) = A ((D ^ n) y) :=
        LinearMap.congr_fun (hDA.pow_left n).eq y
      simp only [pow_succ, mul_apply_eq_comp]
      rw [ih, hcomm, hstep, mul_assoc]
      rw [show D ((D ^ n) y) = (D ^ n) (D y) from
        LinearMap.congr_fun ((Commute.refl D).pow_right n).eq y]
  have hinj : Function.Injective A := by
    intro x y h
    apply sub_eq_zero.mp
    apply hN.1
    intro z
    rw [← hIso]
    simp [map_sub, h]
  have hsurj : Function.Surjective (A ^ k : End K V) := by
    simpa only [pow_apply_eq_iterate, Function.Surjective] using
      (LinearMap.surjective_of_injective hinj).iterate k
  let C := B.comp (D ^ k) (D ^ k)
  have hC : C.IsAlt := fun x => hAlt ((D ^ k) x)
  have hε0 : (-ε) ^ k ≠ 0 := pow_ne_zero _ (by rcases hε with rfl | rfl <;> simp)
  have hpair (x y : V) : B ((D ^ (2 * k)) x) ((A ^ k) y) = (-ε) ^ k * C x y := by
    simpa only [two_mul, pow_add, mul_apply_eq_comp, C, BilinForm.comp_apply] using
      hpow k ((D ^ k) x) y
  have hker : C.ker = LinearMap.ker (D ^ (2 * k)) := by
    ext x
    constructor
    · intro hx
      apply hN.1
      intro z
      obtain ⟨y, rfl⟩ := hsurj z
      rw [hpair, show C x = 0 from hx]
      simp
    · intro hx
      apply LinearMap.ext
      intro y
      have h := hpair x y
      rw [show (D ^ (2 * k)) x = 0 from hx, map_zero, LinearMap.zero_apply] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hε0
  have heven := even_finrank_quot_ker C hC
  rw [hker, (D ^ (2 * k)).quotKerEquivRange.finrank_eq] at heven
  exact heven

end SymplecticIsometry

namespace SymplecticIsometry

variable {K : Type*} [Field K]

private theorem block_eq_nil_add_scalar (s : ℕ) (a : K) :
    J s a = J s (0 : K) + a • 1 := by
  apply (Pi.basisFun K (Fin s)).ext
  intro j
  rw [Pi.basisFun_apply]
  funext i
  change ((jordanBlock s a).mulVec (Pi.single j 1)) i =
    ((jordanBlock s 0).mulVec (Pi.single j 1)) i + a * ((Pi.single j 1 : Fin s → K) i)
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, jordanBlock_apply, Pi.single_apply,
    Fin.ext_iff]
  split_ifs <;> simp_all

private theorem nil_apply_basis (s : ℕ) (j : Fin s) :
    J s (0 : K) (Pi.basisFun K (Fin s) j) =
      if 1 ≤ j.val then Pi.basisFun K (Fin s) ⟨j.val - 1, by omega⟩ else 0 := by
  funext i
  by_cases h : 1 ≤ j.val <;>
    simp only [h, ite_true, ite_false, Pi.basisFun_apply, J, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, Matrix.col_apply, jordanBlock_apply, ite_self, Pi.single_apply,
      Fin.ext_iff, Pi.zero_apply] <;> split_ifs <;> first | rfl | omega

private theorem nil_pow_apply_basis (s m : ℕ) (j : Fin s) :
    (J s (0 : K) ^ m) (Pi.basisFun K (Fin s) j) =
      if m ≤ j.val then Pi.basisFun K (Fin s) ⟨j.val - m, by omega⟩ else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    split_ifs with h
    · rw [nil_apply_basis]
      simp only
      split_ifs <;> first | rfl | omega
    · rw [nil_apply_basis]
      simp only
      split_ifs <;> first | rfl | omega
    · omega
    · exact map_zero _

/-- The range of the `m`th power of the zero-diagonal block is spanned by its
first `s - m` standard basis vectors; in particular this includes the zero range for `s ≤ m`. -/
private theorem range_nilBlock_pow (s m : ℕ) :
    range (J s (0 : K) ^ m) = Submodule.span K (Set.range (fun t : Fin (s - m) ↦
      Pi.basisFun K (Fin s) ⟨t.val, by omega⟩)) := by
  let b := Pi.basisFun K (Fin s)
  let f := J s (0 : K) ^ m
  change range f = _
  apply le_antisymm
  · rw [← Submodule.map_top, ← b.span_eq, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    change (J s (0 : K) ^ m) (Pi.basisFun K (Fin s) j) ∈ _
    rw [nil_pow_apply_basis]
    split_ifs with h
    · exact Submodule.subset_span ⟨⟨j.val - m, by omega⟩, rfl⟩
    · exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    refine ⟨b ⟨t.val + m, by omega⟩, ?_⟩
    dsimp only [f, b]
    rw [nil_pow_apply_basis, ite_eq_left (by dsimp; omega)]
    congr 2
    simp

/-- The rank contribution of a block at its own eigenvalue. -/
private theorem finrank_range_shiftedBlock_pow_self (s : ℕ) (u : K) (m : ℕ) :
    finrank K (range ((J s u - u • 1) ^ m)) = s - m := by
  rw [block_eq_nil_add_scalar s u, add_sub_cancel_right, range_nilBlock_pow]
  let e : Fin (s - m) → Fin s := fun t ↦ ⟨t.val, by omega⟩
  have he : Function.Injective e := fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := s)) h)
  change finrank K (Submodule.span K (Set.range (Pi.basisFun K (Fin s) ∘ e))) = _
  rw [finrank_span_eq_card ((Pi.basisFun K (Fin s)).linearIndependent.comp e he), Fintype.card_fin]

/-- Shifting a block by a different eigenvalue gives an invertible endomorphism. -/
private theorem isUnit_shiftedBlock_of_ne (s : ℕ) {a u : K} (h : a ≠ u) :
    IsUnit (J s a - u • 1) := by
  have hnil : IsNilpotent (J s (0 : K)) := by
    refine ⟨s, (Pi.basisFun K (Fin s)).ext (fun j ↦ ?_)⟩
    rw [nil_pow_apply_basis, ite_eq_right (Nat.not_le_of_lt j.isLt), LinearMap.zero_apply]
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map
    (algebraMap K (End K (Fin s → K)))
  rw [block_eq_nil_add_scalar s a, add_sub_assoc, ← sub_smul a u (1 : End K (Fin s → K)),
    ← Algebra.algebraMap_eq_smul_one]
  exact hnil.isUnit_add_right_of_commute hu (Algebra.commute_algebraMap_right _ _)

section Pi

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- A vector in the image of a product map amounts to one vector in each component image. -/
private def piMapRangeEquiv (f : ∀ i, End K (V i)) :
    range (piMap f) ≃ₗ[K] (∀ i, range (f i)) where
  toFun x i := ⟨x.val i, by obtain ⟨y, hy⟩ := x.property; exact ⟨y i, congrFun hy i⟩⟩
  invFun x := ⟨fun i ↦ (x i).val, by
    choose y hy using fun i ↦ (x i).property
    exact ⟨y, funext hy⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shifted_piMap_pow (f : ∀ i, End K (V i)) (u : K) (m : ℕ) :
    (piMap f - u • 1) ^ m = piMap (fun i ↦ (f i - u • 1) ^ m) := by
  induction m with
  | zero => ext x i; rfl
  | succ m ih =>
    rw [pow_succ', ih]
    apply LinearMap.ext
    intro x
    funext i
    change (f i - u • 1) (((f i - u • 1) ^ m) (x i)) = ((f i - u • 1) ^ (m + 1)) (x i)
    rw [pow_succ', mul_apply_eq_comp]

end Pi

/-- The shifted power rank is the sum of the individual Jordan block contributions. -/
private theorem finrank_range_shiftedPi_pow [DecidableEq K] {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K)
    (u : K) (m : ℕ) :
    finrank K (range ((piMap (fun i ↦ J (d i + 1) (a i)) - u • 1) ^ m)) =
      ∑ i, if a i = u then d i + 1 - m else d i + 1 := by
  rw [shifted_piMap_pow, (piMapRangeEquiv _).finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [h, finrank_range_shiftedBlock_pow_self]
  · rw [(LinearMap.isUnit_iff_range_eq_top _).mp ((isUnit_shiftedBlock_of_ne _ h).pow m),
      finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- The second difference of shifted power ranks counts the blocks at `u` of size `m + 1`. -/
private theorem jordanBlock_multiplicity_from_shifted_power_ranks {k : ℕ} (d : Fin k → ℕ)
    (a : Fin k → K) :
    let T := piMap (fun i ↦ J (d i + 1) (a i))
    ∀ (u : K) (m : ℕ), let R := fun n : ℕ ↦ finrank K (range ((T - u • 1) ^ n))
      R m + R (m + 2) = 2 * R (m + 1) + Nat.card {i : Fin k // a i = u ∧ d i + 1 = m + 1} := by
  classical
  dsimp only
  intro u m
  have hcount : Nat.card {i : Fin k // a i = u ∧ d i + 1 = m + 1} =
      ∑ i, if a i = u ∧ d i + 1 = m + 1 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
  simp only [finrank_range_shiftedPi_pow, hcount, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : a i = u <;> by_cases hd : d i = m <;> simp [ha, hd] <;> omega

end SymplecticIsometry

namespace SymplecticIsometry

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Conjugating a linear endomorphism preserves the dimension of its image. -/
private theorem finrank_range_conj (e : V ≃ₗ[K] V) (f : End K V) :
    finrank K (range ((LinearEquiv.conjAlgEquiv K e) f)) = finrank K (range f) := by
  change finrank K (range ((e.toLinearMap.comp f).comp e.symm.toLinearMap)) = _
  rw [range_comp_of_range_eq_top _ e.symm.range, range_comp, e.finrank_map_eq]

/-- Reversibility pairs the ranks of all powers of reciprocal scalar shifts. -/
private theorem finrank_range_sub_pow_eq_inv (A : End K V) (hA : IsUnit A) (hr : Rev A)
    (u : K) (hu : u ≠ 0) (k : ℕ) :
    finrank K (range ((A - u • 1) ^ k)) = finrank K (range ((A - u⁻¹ • 1) ^ k)) := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨e, he⟩ := hr
  let B : End K V := ↑a⁻¹
  have hconj : (LinearEquiv.conjAlgEquiv K e) (a : End K V) = B := by
    ext x
    apply ((End.isUnit_iff _).mp a.isUnit).injective
    rw [LinearEquiv.conjAlgEquiv_apply_apply, he, e.apply_symm_apply]
    exact (DFunLike.congr_fun a.mul_inv x).symm
  let C : End K V := (-u) • B
  have hC : IsUnit C := a⁻¹.isUnit.smul (Units.mk0 (-u) (neg_ne_zero.mpr hu))
  have hcomm : Commute ((a : End K V) - u⁻¹ • 1) C :=
    (((Commute.refl (a : End K V)).units_inv_right).sub_left
      ((Commute.one_left B).smul_left u⁻¹)).smul_right (-u)
  have hfactor : B - u • 1 = ((a : End K V) - u⁻¹ • 1) * C := by
    change B - u • 1 = ((a : End K V) - u⁻¹ • 1) * ((-u) • (↑a⁻¹ : End K V))
    rw [mul_smul_comm, sub_mul, a.mul_inv, smul_mul_assoc, one_mul, smul_sub, smul_smul]
    simp [B, hu, sub_eq_add_neg, add_comm]
  calc
    _ = finrank K (range ((LinearEquiv.conjAlgEquiv K e) (((a : End K V) - u • 1) ^ k))) :=
      (finrank_range_conj e _).symm
    _ = finrank K (range ((((a : End K V) - u⁻¹ • 1) ^ k) * C ^ k)) := by
      rw [map_pow, map_sub, map_smul, map_one, hconj, hfactor, hcomm.mul_pow]
    _ = _ := by
      exact congrArg (fun p : Submodule K V ↦ finrank K p)
        (range_comp_of_range_eq_top _
          (range_eq_top.mpr ((End.isUnit_iff _).mp (hC.pow k)).surjective))

/-- In an invertible product of nonempty Jordan blocks every chain head has nonzero eigenvalue. -/
private theorem ne_zero_of_isUnit_piMap_jordan {ι : Type*} (d : ι → ℕ) (a : ι → K)
    (h : IsUnit (piMap fun i ↦ J (d i + 1) (a i))) : ∀ i, a i ≠ 0 := by
  classical
  intro i hi
  let v : (j : ι) → Fin (d j + 1) → K := Pi.single i (Pi.single 0 1)
  let A := piMap fun j ↦ J (d j + 1) (a j)
  have hv : A v = 0 := by
    funext j
    change J (d j + 1) (a j) (v j) = 0
    by_cases hj : j = i
    · subst j
      funext r
      simp [v, J, Matrix.col_apply, jordanBlock, hi]
    · simp [v, Pi.single_eq_of_ne hj]
  have hz : v = 0 := ((End.isUnit_iff A).mp h).injective (hv.trans (map_zero A).symm)
  have := congrArg (fun w : (j : ι) → Fin (d j + 1) → K ↦ w i 0) hz
  simp [v] at this

end SymplecticIsometry

namespace SymplecticIsometry

variable {K : Type*} [Field K]

/-- Compare the two identifications with the dual. The preserved form need not be alternating. -/
private theorem rev_of_isom_of_selfAdjoint {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {T : End K V} {C H : BilinForm K V}
    (hC : C.Nondegenerate) (hH : H.Nondegenerate) (hTC : Isom T C)
    (hTH : ∀ x y, H (T x) y = H x (T y)) : Rev T := by
  let e := (C.toDual hC).trans (H.toDual hH).symm
  have he (x y : V) : H (e x) y = C x y := by
    exact H.apply_toDual_symm_apply (hB := hH) (C.toDual hC x) y
  refine ⟨e, fun x => (H.toDual hH).injective ?_⟩
  apply LinearMap.ext
  intro y
  change H (T (e (T x))) y = H (e x) y
  rw [hTH, he, hTC, he]

/-- The antidiagonal pairing in one Jordan block. -/
private noncomputable def blockForm (K : Type*) [Field K] (s : ℕ) :
    BilinForm K (Fin s → K) :=
  ∑ j : Fin s, (LinearMap.mul K K).compl₁₂ (proj j) (proj j.rev)

private theorem blockForm_apply {s : ℕ} (x y : Fin s → K) :
    blockForm K s x y = ∑ j, x j * y j.rev := by
  simp [blockForm, LinearMap.sum_apply]

private theorem blockForm_separates {s : ℕ} (x : Fin s → K)
    (hx : ∀ y, blockForm K s x y = 0) : x = 0 := by
  classical
  funext j
  have h := hx (Pi.single j.rev 1)
  simpa [blockForm_apply, Pi.single_apply, Fin.rev_inj, mul_ite] using h

/-- Reversing both indices identifies a Jordan block with its transpose. -/
private theorem jordanBlock_reflect {s : ℕ} (u : K) (j t : Fin s) :
    jordanBlock s u j t = jordanBlock s u t.rev j.rev := by
  have h : t.rev.val + 1 = j.rev.val ↔ j.val + 1 = t.val := by
    simp only [Fin.val_rev]
    omega
  have heq : t.rev = j.rev ↔ j = t := Fin.rev_inj.trans eq_comm
  simp only [jordanBlock_apply, h, heq]

private theorem blockForm_selfAdjoint {s : ℕ} (u : K) (x y : Fin s → K) :
    blockForm K s (J s u x) y = blockForm K s x (J s u y) := by
  simp only [blockForm_apply, J, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  calc
    _ = ∑ j : Fin s, x t * (jordanBlock s u t.rev j.rev * y j.rev) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [jordanBlock_reflect u j t]
      ring
    _ = _ := Equiv.sum_comp Fin.revPerm (fun j => x t * (jordanBlock s u t.rev j * y j))

/-- Orthogonal sum of the antidiagonal pairings. -/
private noncomputable def productForm {k : ℕ} (K : Type*) [Field K] (d : Fin k → ℕ) :
    BilinForm K ((i : Fin k) → Fin (d i + 1) → K) :=
  ∑ i, (blockForm K (d i + 1)).compl₁₂ (proj i) (proj i)

private theorem productForm_apply {k : ℕ} (d : Fin k → ℕ)
    (x y : (i : Fin k) → Fin (d i + 1) → K) :
    productForm K d x y = ∑ i, blockForm K (d i + 1) (x i) (y i) := by
  simp [productForm, LinearMap.sum_apply]

private theorem productForm_nondegenerate {k : ℕ} (d : Fin k → ℕ) :
    (productForm K d).Nondegenerate := by
  classical
  apply BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  funext i
  apply blockForm_separates
  intro y
  have h := hx (Pi.single i y)
  rw [productForm_apply, Finset.sum_eq_single i] at h
  · simpa using h
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

/-- A product of split Jordan blocks preserving a nondegenerate alternating form is reversible. -/
private theorem rev_piMap_jordanBlock_of_has {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K)
    (h : Has (LinearMap.piMap fun i => J (d i + 1) (a i))) :
    Rev (LinearMap.piMap fun i => J (d i + 1) (a i)) := by
  obtain ⟨C, _, hC, hTC⟩ := h
  apply rev_of_isom_of_selfAdjoint hC (productForm_nondegenerate d) hTC
  intro x y
  rw [productForm_apply, productForm_apply]
  exact Finset.sum_congr rfl fun i _ => blockForm_selfAdjoint (a i) (x i) (y i)

end SymplecticIsometry

namespace SymplecticIsometry

/-- Pair indices of equal length and reciprocal weight. Only blocks of even length and
weight `1` or `-1` may be fixed. No restriction on the characteristic is needed. -/
private theorem exists_reciprocal_involution {K : Type*} [Field K] {n : ℕ}
    (s : Fin n → ℕ) (a : Fin n → K) (ha : ∀ i, a i ≠ 0)
    (hrec : ∀ u : K, u ≠ 0 → ∀ r : ℕ,
      Nat.card {i // a i = u ∧ s i = r} = Nat.card {i // a i = u⁻¹ ∧ s i = r})
    (hfix : ∀ u : K, (u = 1 ∨ u = -1) → ∀ r : ℕ, Odd r →
      Even (Nat.card {i // a i = u ∧ s i = r})) :
    ∃ τ : Fin n ≃ Fin n, (∀ i, τ (τ i) = i) ∧ (∀ i, s (τ i) = s i) ∧
      (∀ i, a (τ i) = (a i)⁻¹) ∧
      (∀ i, τ i = i → (a i = 1 ∨ a i = -1) ∧ Even (s i)) := by
  classical
  let F (u : K) (r : ℕ) := {i // a i = u ∧ s i = r}
  let card (u : K) (r : ℕ) := Nat.card (F u r)
  let enum (u : K) (r : ℕ) := Finite.equivFin (F u r)
  let rank (i : Fin n) : ℕ := (enum (a i) (s i) ⟨i, rfl, rfl⟩).val
  have rank_lt (i : Fin n) : rank i < card (a i) (s i) :=
    (enum (a i) (s i) ⟨i, rfl, rfl⟩).isLt
  have rank_spec {u r} (x : F u r) : rank x.val = (enum u r x).val := by
    obtain ⟨i, rfl, rfl⟩ := x
    rfl
  have index_ext {i j : Fin n} (hu : a i = a j) (hr : s i = s j)
      (hk : rank i = rank j) : i = j := by
    let x : F (a j) (s j) := ⟨i, hu, hr⟩
    let y : F (a j) (s j) := ⟨j, rfl, rfl⟩
    exact congrArg Subtype.val ((enum (a j) (s j)).injective
      (Fin.ext ((rank_spec x).symm.trans (hk.trans (rank_spec y)))))
  -- On an odd-length self-reciprocal fiber, reversal interchanges the two halves.
  -- Everywhere else retain the rank, including on non-self-reciprocal fibers.
  let turn (u : K) (r k : ℕ) := if u = u⁻¹ ∧ Odd r then card u r - 1 - k else k
  have turn_turn (u : K) (r k : ℕ) (hc : card u r = card u⁻¹ r) (hk : k < card u r) :
      turn u⁻¹ r (turn u r k) = k := by
    by_cases h : u = u⁻¹ ∧ Odd r
    · simp only [turn, inv_inv, ite_eq_left h, ite_eq_left (And.intro h.1.symm h.2), ← hc]
      omega
    · have h' : ¬ (u⁻¹ = u ∧ Odd r) := fun H => h ⟨H.1.symm, H.2⟩
      simp only [turn, inv_inv, ite_eq_right h, ite_eq_right h']
  have partner (i : Fin n) : ∃ j, a j = (a i)⁻¹ ∧ s j = s i ∧
      rank j = turn (a i) (s i) (rank i) := by
    have hc : card (a i) (s i) = card (a i)⁻¹ (s i) := hrec _ (ha i) _
    have hk := rank_lt i
    have hlt : turn (a i) (s i) (rank i) < card (a i)⁻¹ (s i) := by
      rw [← hc]
      dsimp only [turn]
      split <;> omega
    let k : Fin (card (a i)⁻¹ (s i)) := ⟨_, hlt⟩
    let x := (enum (a i)⁻¹ (s i)).symm k
    exact ⟨x.val, x.property.1, x.property.2,
      (rank_spec x).trans (congrArg Fin.val ((enum (a i)⁻¹ (s i)).apply_symm_apply k))⟩
  choose f hf using partner
  have hinv : Function.Involutive f := by
    intro i
    obtain ⟨hu, hr, hk⟩ := hf i
    obtain ⟨hu', hr', hk'⟩ := hf (f i)
    apply index_ext
    · simpa only [hu, inv_inv] using hu'
    · exact hr'.trans hr
    · rw [hk', hu, hr, hk]
      exact turn_turn _ _ _ (hrec _ (ha i) _) (rank_lt i)
  refine ⟨hinv.toPerm f, hinv, fun i => (hf i).2.1, fun i => (hf i).1, ?_⟩
  intro i hi
  change f i = i at hi
  obtain ⟨hu, _, hk⟩ := hf i
  rw [hi] at hu hk
  have hsign : a i = 1 ∨ a i = -1 := sq_eq_one_iff.mp (by
    calc a i ^ 2 = a i * a i := pow_two _
         _ = (a i)⁻¹ * a i := congrArg (· * a i) hu
         _ = 1 := inv_mul_cancel₀ (ha i))
  refine ⟨hsign, Nat.not_odd_iff_even.mp (fun hodd => ?_)⟩
  have hc : Even (card (a i) (s i)) := hfix _ hsign _ hodd
  obtain ⟨m, hm⟩ := hc
  have hlt := rank_lt i
  simp only [turn, ite_eq_left (And.intro hu hodd)] at hk
  omega

end SymplecticIsometry

namespace SymplecticIsometry

variable {K : Type*} [Field K]

private theorem nondeg_of_alt_left {V : Type*} [AddCommGroup V] [Module K V]
    {B : BilinForm K V} (ha : B.IsAlt) (hl : B.SeparatingLeft) : B.Nondegenerate :=
  ⟨hl, fun x hx => hl x fun y => ha.eq_iff.mpr (hx y)⟩

/-- Take the orthogonal sum of invariant forms over a finite family. -/
private theorem has_piMap {I : Type*} [Finite I] {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (A : ∀ i, End K (W i)) (h : ∀ i, Has (A i)) : Has (piMap A) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  choose B ha hn hi using h
  let C : BilinForm K (∀ i, W i) := ∑ i, (B i).comp (proj i) (proj i)
  have ev (x y : ∀ i, W i) : C x y = ∑ i, B i (x i) (y i) := by
    simp only [C, LinearMap.sum_apply, BilinForm.comp_apply, proj_apply]
  have alt : C.IsAlt := fun x => by simp [ev, fun i => (ha i).self_eq_zero]
  refine ⟨C, alt, nondeg_of_alt_left alt ?_, ?_⟩
  · intro x hx
    funext i
    apply (hn i).1
    intro y
    have e := hx (Pi.single i y)
    rw [ev, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Pi.single_eq_same] at e
    · exact e
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
  · intro x y
    rw [ev, ev]
    exact Finset.sum_congr rfl fun i _ => hi i (x i) (y i)

/-- Orthogonal sum for two invariant forms on possibly different spaces. -/
private theorem has_prodMap {V U : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] {A : End K V} {D : End K U}
    (hA : Has A) (hD : Has D) : Has (A.prodMap D) := by
  obtain ⟨B, ba, bn, bi⟩ := hA
  obtain ⟨E, ea, en, ei⟩ := hD
  let C := B.comp (fst K V U) (fst K V U) + E.comp (snd K V U) (snd K V U)
  have ev (x y : V × U) : C x y = B x.1 y.1 + E x.2 y.2 := rfl
  have alt : C.IsAlt := fun x => by rw [ev, ba x.1, ea x.2, add_zero]
  refine ⟨C, alt, nondeg_of_alt_left alt ?_, ?_⟩
  · intro x hx
    apply Prod.ext
    · apply bn.1
      intro y
      simpa [ev] using hx (y, 0)
    · apply en.1
      intro y
      simpa [ev] using hx (0, y)
  · intro x y
    exact congrArg₂ (· + ·) (bi x.1 y.1) (ei x.2 y.2)

/-- Glue along the orbits of an involution. Only the fixed fibers and the products of the two
fibers in nontrivial orbits need invariant forms. The fibers need not be finite dimensional. -/
private theorem has_piMap_of_involutive {I : Type*} [Finite I] {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (A : ∀ i, End K (W i)) (τ : I → I) (hτ : Function.Involutive τ)
    (hfixed : ∀ i, τ i = i → Has (A i))
    (pairInv : ∀ i j, τ i = j → j ≠ i → Has ((A i).prodMap (A j))) : Has (piMap A) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let : LinearOrder I := (Fintype.equivFin I).linearOrder
  let F := {i : I // τ i = i}
  let P := {i : I // i < τ i}
  let X := (f : F) → W f.val
  let Y := (p : P) → W p.val × W (τ p.val)
  let split : (∀ i, W i) →ₗ[K] X × Y :=
    (pi fun f : F => proj f.val).prod (pi fun p : P => (proj p.val).prod (proj (τ p.val)))
  have inj : Function.Injective split := by
    intro x y h
    funext i
    rcases lt_trichotomy i (τ i) with hp | hf | hq
    · exact congrArg (fun z : X × Y => (z.2 ⟨i, hp⟩).1) h
    · exact congrArg (fun z : X × Y => z.1 ⟨i, hf.symm⟩) h
    · let p : P := ⟨τ i, by simpa only [hτ i] using hq⟩
      have e : x (τ (τ i)) = y (τ (τ i)) := congrArg (fun z : X × Y => (z.2 p).2) h
      exact Eq.mp (congrArg (fun j => x j = y j) (hτ i)) e
  have surj : Function.Surjective split := by
    intro z
    let x (i : I) : W i :=
      if hf : τ i = i then z.1 ⟨i, hf⟩
      else if hp : i < τ i then (z.2 ⟨i, hp⟩).1
      else (hτ i) ▸ (z.2 ⟨τ i, by rw [hτ i]; exact lt_of_le_of_ne (le_of_not_gt hp) hf⟩).2
    refine ⟨x, Prod.ext ?_ ?_⟩
    · funext ⟨i, hi⟩
      change x i = z.1 ⟨i, hi⟩
      simp only [x, dite_eq_left hi]
    · funext p
      apply Prod.ext
      · obtain ⟨i, hi⟩ := p
        change x i = (z.2 ⟨i, hi⟩).1
        simp only [x, dite_eq_right (ne_of_gt hi), dite_eq_left hi]
      · change x (τ p.val) = (z.2 p).2
        have hn : τ (τ p.val) ≠ τ p.val := by rw [hτ]; exact p.property.ne
        have hl : ¬ τ p.val < τ (τ p.val) := by rw [hτ]; exact not_lt_of_gt p.property
        simp only [x, dite_eq_right hn, dite_eq_right hl]
        have cast_snd (p q : P) (e : p = q) (he : τ p.val = τ q.val) :
            (he ▸ (z.2 p).2 : W (τ q.val)) = (z.2 q).2 := by subst q; rfl
        apply cast_snd
        exact Subtype.ext (hτ p.val)
  let D : End K (X × Y) := (piMap fun f : F => A f.val).prodMap
    (piMap fun p : P => (A p.val).prodMap (A (τ p.val)))
  have hD : Has D := has_prodMap (has_piMap _ fun f : F => hfixed f.val f.property)
    (has_piMap _ fun p : P => pairInv p.val (τ p.val) rfl (ne_of_gt p.property))
  obtain ⟨B, ba, bn, bi⟩ := hD
  let C := B.comp split split
  have alt : C.IsAlt := fun x => ba (split x)
  refine ⟨C, alt, nondeg_of_alt_left alt ?_, fun x y => bi (split x) (split y)⟩
  intro x hx
  apply inj
  rw [map_zero]
  apply bn.1
  intro y
  obtain ⟨y, rfl⟩ := surj y
  exact hx y

end SymplecticIsometry

open scoped Matrix

namespace SymplecticIsometry

variable {K : Type*} [Field K]

private def crossEntry (u : K) : ℕ → ℕ → K
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | i + 1, k + 1 => -(u⁻¹ ^ 2) * crossEntry u i k - u⁻¹ * crossEntry u i (k + 1)

private theorem crossEntry_above (u : K) {i k : ℕ} (h : i < k) : crossEntry u i k = 0 := by
  induction i generalizing k with
  | zero => cases k <;> simp_all [crossEntry]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k => simp [crossEntry, ih (show i < k by omega), ih (show i < k + 1 by omega)]

private theorem crossEntry_diag (u : K) (i : ℕ) : crossEntry u i i = (-(u⁻¹ ^ 2)) ^ i := by
  induction i with
  | zero => simp [crossEntry]
  | succ i ih =>
    rw [crossEntry, ih, crossEntry_above u (Nat.lt_succ_self i), pow_succ' (-(u⁻¹ ^ 2))]
    simp

private def crossGram (s : ℕ) (u : K) : Matrix (Fin s) (Fin s) K :=
  fun i j => crossEntry u i.val j.rev.val

private theorem crossGram_det_ne_zero (s : ℕ) {u : K} (hu : u ≠ 0) : (crossGram s u).det ≠ 0 := by
  classical
  let D : Matrix (Fin s) (Fin s) K := fun i k => crossEntry u i.val k.val
  have ht : D.IsLowerTriangular := fun _ _ h => crossEntry_above u h
  have hd : D.det ≠ 0 := ht.det_ne_zero_iff.mpr fun i => by
    change crossEntry u i.val i.val ≠ 0
    rw [crossEntry_diag]
    exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hu)))
  change (D.submatrix _root_.id Fin.revPerm).det ≠ 0
  rw [Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin s))) with h | h <;>
    simp [h, hd]

private theorem crossJ_zero (d : ℕ) (u : K) :
    J (d + 1) u (Pi.single 0 1) = u • Pi.single 0 1 := by
  change (jordanBlock _ u) *ᵥ Pi.single 0 1 = _
  rw [Matrix.mulVec_single_one]
  ext i
  by_cases hi : i = 0 <;> simp [Matrix.col, jordanBlock, hi]

private theorem crossJ_succ {d : ℕ} (u : K) (j : Fin d) :
    J (d + 1) u (Pi.single j.succ 1) = u • Pi.single j.succ 1 + Pi.single j.castSucc 1 := by
  change (jordanBlock _ u) *ᵥ Pi.single j.succ 1 = _
  rw [Matrix.mulVec_single_one]
  ext i
  have hv : (i.val = j.val) ↔ i = j.castSucc := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hne : j.castSucc ≠ j.succ := by intro h; have := congrArg Fin.val h; simp at this
  by_cases h : i = j.castSucc
  · subst i; simp [Matrix.col, jordanBlock, hne]
  · simp [Matrix.col, jordanBlock, Pi.single_apply, hv, h, mul_ite]

/-- Invariance of the cross-pairing, verified in the two standard Jordan bases. -/
private theorem crossGram_invariant (s : ℕ) (u : K) (hu : u ≠ 0) (x y : Fin s → K) :
    (crossGram s u).toBilin' (J s u x) (J s u⁻¹ y) = (crossGram s u).toBilin' x y := by
  classical
  let M := crossGram s u
  suffices h : M.toBilin'.comp (J s u) (J s u⁻¹) = M.toBilin' from
    congrArg (fun C : BilinForm K _ => C x y) h
  apply LinearMap.BilinForm.toMatrix'.injective
  ext i j
  simp only [LinearMap.BilinForm.toMatrix'_apply, LinearMap.BilinForm.comp_apply]
  cases s with
  | zero => exact Fin.elim0 i
  | succ d =>
    change (crossGram (d + 1) u).toBilin' _ _ = (crossGram (d + 1) u).toBilin' _ _
    refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j <;>
      simp only [crossJ_zero, crossJ_succ, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, Matrix.toBilin'_single, crossGram,
        Fin.rev_zero, Fin.val_last, Fin.val_zero, Fin.rev_castSucc, Fin.rev_succ,
        Fin.val_castSucc, Fin.val_succ]
    · field_simp
    · rw [crossEntry_above u (Nat.zero_lt_succ _)]
      field_simp
      simp
    · rw [crossEntry_above u p.isLt]
      field_simp
      simp
    · simp only [crossEntry]
      field_simp
      ring

private theorem exists_nondegenerate_crossPairing (s : ℕ) (u : K) (hu : u ≠ 0) :
    ∃ C : BilinForm K (Fin s → K), C.Nondegenerate ∧
      ∀ x y, C (J s u x) (J s u⁻¹ y) = C x y :=
  ⟨_, (Matrix.nondegenerate_iff_det_ne_zero.mpr (crossGram_det_ne_zero s hu)).toBilin',
    crossGram_invariant s u hu⟩

end SymplecticIsometry

namespace SymplecticIsometry
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private theorem transport_symm (e : V ≃ₗ[K] W) {A : End K V} {S : End K W}
    (h : ∀ x, e (A x) = S (e x)) (y : W) : e.symm (S y) = A (e.symm y) := by
  apply e.injective
  rw [e.apply_symm_apply, h, e.apply_symm_apply]

private theorem iso_push (e : V ≃ₗ[K] W) {A : End K V} {S : End K W}
    (h : ∀ x, e (A x) = S (e x)) (ha : Has A) : Has S := by
  obtain ⟨B, hB, hn, hi⟩ := ha
  refine ⟨BilinForm.congr e B, fun x => hB (e.symm x), hn.congr e, ?_⟩
  intro x y
  simp only [BilinForm.congr_apply, transport_symm e h]
  exact hi _ _

private theorem rev_push (e : V ≃ₗ[K] W) {A : End K V} {S : End K W}
    (h : ∀ x, e (A x) = S (e x)) (ha : Rev A) : Rev S := by
  obtain ⟨f, hf⟩ := ha
  refine ⟨(e.symm.trans f).trans e, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  change S (e (f (e.symm (S (e x))))) = e (f (e.symm (e x)))
  rw [← h x, e.symm_apply_apply, e.symm_apply_apply, ← h (f (A x)), hf]

private theorem rev_unit_iff (A : (End K V)ˣ) : Rev (A : End K V) ↔
    ∃ e : V ≃ₗ[K] V, ∀ x, e ((A : End K V) x) = (↑(A⁻¹) : End K V) (e x) := by
  have h₁ (x : V) : (↑(A⁻¹) : End K V) ((A : End K V) x) = x :=
    LinearMap.congr_fun (Units.inv_mul A) x
  have h₂ (x : V) : (A : End K V) ((↑(A⁻¹) : End K V) x) = x :=
    LinearMap.congr_fun (Units.mul_inv A) x
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun x => (h₁ _).symm.trans (congrArg (↑(A⁻¹) : End K V) (he x))⟩
  · rintro ⟨e, he⟩
    exact ⟨e, fun x => by rw [he, h₂]⟩

private theorem cross_to_hyperbolic {S T : End K V} (C : BilinForm K V) (hn : C.Nondegenerate)
    (hi : ∀ x y, C (S x) (T y) = C x y) : Has (S.prodMap T) := by
  let F := C.compl₁₂ (LinearMap.fst K V V) (LinearMap.snd K V V)
  let B : BilinForm K (V × V) := F - F.flip
  have ev (x y : V × V) : B x y = C x.1 y.2 - C y.1 x.2 := rfl
  have ha : B.IsAlt := fun x => sub_self _
  refine ⟨B, ha, ha.isRefl.nondegenerate_iff_separatingLeft.mpr ?_, ?_⟩
  · intro x hx
    apply Prod.ext
    · apply hn.1; intro y; simpa [ev] using hx (0,y)
    · apply hn.2; intro y; simpa [ev] using hx (y,0)
  · intro x y
    change C (S x.1) (T y.2) - C (S y.1) (T x.2) = C x.1 y.2 - C y.1 x.2
    rw [hi, hi]

private theorem jordan_coordinates (T : End K V) {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K)
    (b : Basis (Σ i, Fin (d i + 1)) K V) (h0 : ∀ i, T (b ⟨i, 0⟩) = a i • b ⟨i, 0⟩)
    (hs : ∀ i (j : Fin (d i)), T (b ⟨i, j.succ⟩) = a i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩) :
    ∃ e : V ≃ₗ[K] ((i : Fin k) → Fin (d i + 1) → K),
      ∀ x, e (T x) = piMap (fun i => J (d i + 1) (a i)) (e x) := by
  let e := b.equivFun.trans (LinearEquiv.piCurry K fun i (_ : Fin (d i + 1)) => K)
  refine ⟨e, fun x => ?_⟩
  have h := T.toMatrix_mulVec_repr b b x
  rw [LinearMap.toMatrix_eq_blockDiagonal_jordanBlock d b T a h0 hs] at h
  funext i j
  change b.repr (T x) ⟨i, j⟩ = _
  rw [← congrFun h ⟨i, j⟩]
  change (∑ q : Σ l, Fin (d l + 1),
    Matrix.blockDiagonal' (fun l => jordanBlock (d l + 1) (a l)) ⟨i, j⟩ q * b.repr x q) =
    ∑ l, jordanBlock (d i + 1) (a i) j l * b.repr x ⟨i, l⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro l _ hl; simp [Matrix.blockDiagonal'_apply_ne _ _ _ hl.symm]
  · simp

end SymplecticIsometry

namespace SymplecticIsometry
open Module LinearMap
variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- The signed difference of the two reciprocal cross-pairings is nondegenerate on an even
self-reciprocal chain: reversing the columns gives a triangular matrix with diagonal `±2`. -/
private theorem has_fixed_even (s : ℕ) (u : K) (hu : u = 1 ∨ u = -1) (hs : Even s) :
    Has (J s u) := by
  have hn : u ≠ 0 := by rcases hu with rfl | rfl <;> simp
  have hi : u⁻¹ = u := by rcases hu with rfl | rfl <;> simp
  have hu2 : u⁻¹ ^ 2 = 1 := by rcases hu with rfl | rfl <;> simp
  let C := (crossGram s u).toBilin'
  let B := C - C.flip
  have ev (x y : Fin s → K) : B x y = C x y - C y x := rfl
  have hC (x y : Fin s → K) : C (J s u x) (J s u y) = C x y := by
    simpa only [hi] using crossGram_invariant s u hn x y
  refine ⟨B, fun x => (ev x x).trans (sub_self _), ?_, ?_⟩
  · let G := crossGram s u - (crossGram s u).transpose
    have hG : G.toBilin' = B := by
      apply (Pi.basisFun K (Fin s)).ext
      intro i
      apply (Pi.basisFun K (Fin s)).ext
      intro j
      simp only [Pi.basisFun_apply, ev, C, G, Matrix.toBilin'_single, Matrix.sub_apply,
        Matrix.transpose_apply]
    rw [← hG, BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]
    let D := G.submatrix _root_.id Fin.revPerm
    have ht : D.IsLowerTriangular := by
      intro i j h
      change crossEntry u i.val j.rev.rev.val - crossEntry u j.rev.val i.rev.val = 0
      have hij : i.val < j.val := h
      rw [Fin.rev_rev, crossEntry_above u hij, crossEntry_above u (by
        simp only [Fin.val_rev]; have := j.isLt; omega), sub_zero]
    have diag (i : Fin s) : D i i ≠ 0 := by
      change crossEntry u i.val i.rev.rev.val - crossEntry u i.rev.val i.rev.val ≠ 0
      rw [Fin.rev_rev, crossEntry_diag, crossEntry_diag, hu2,
        neg_one_pow_eq_pow_mod_two i.val, neg_one_pow_eq_pow_mod_two i.rev.val]
      have he := Nat.even_iff.mp hs
      have hrev := Fin.val_rev i
      have il := i.isLt
      rcases Nat.mod_two_eq_zero_or_one i.val with h | h
      · rw [h, show i.rev.val % 2 = 1 by omega, pow_zero, pow_one, sub_neg_eq_add]
        exact (one_add_one_eq_two (R := K)) ▸ NeZero.ne _
      · rw [h, show i.rev.val % 2 = 0 by omega, pow_one, pow_zero]
        intro hbad
        apply NeZero.ne (2 : K)
        linear_combination -hbad
    have hD := ht.det_ne_zero_iff.mpr diag
    intro hzero
    apply hD
    change (G.submatrix _root_.id Fin.revPerm).det = 0
    rw [Matrix.det_permute', hzero, mul_zero]
  · intro x y; rw [ev, ev, hC, hC]

omit [NeZero (2 : K)] in
private theorem has_reciprocal_pair {s t : ℕ} {u v : K} (hu : u ≠ 0) (hst : s = t)
    (hvu : v = u⁻¹) : Has ((J s u).prodMap (J t v)) := by
  subst t v
  obtain ⟨C, hn, hi⟩ := exists_nondegenerate_crossPairing s u hu
  exact cross_to_hyperbolic C hn hi

private theorem block_criterion {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K)
    (hu : IsUnit (piMap fun i => J (d i + 1) (a i))) :
    let T := piMap fun i => J (d i + 1) (a i)
    Has T ↔ Rev T ∧ ∀ u : K, (u = 1 ∨ u = -1) → ∀ r : ℕ, Odd r →
      Even (Nat.card {i : Fin k // a i = u ∧ d i + 1 = r}) := by
  classical
  let A i := J (d i + 1) (a i)
  let T := piMap A
  let R (u : K) (m : ℕ) := finrank K (range ((T - u • 1) ^ m))
  let count (u : K) (r : ℕ) := Nat.card {i : Fin k // a i = u ∧ d i + 1 = r}
  have profile (u : K) (m : ℕ) :
      R u m + R u (m + 2) = 2 * R u (m + 1) + count u (m + 1) :=
    jordanBlock_multiplicity_from_shifted_power_ranks d a u m
  constructor
  · intro h
    refine ⟨rev_piMap_jordanBlock_of_has d a h, ?_⟩
    intro u he r hr
    obtain ⟨j, rfl⟩ := hr.exists_bit1
    have h₁ : Even (R u (2*j)) := even_finrank_range_shift_pow h u he j
    have h₂ : Even (R u (2*(j+1))) := even_finrank_range_shift_pow h u he (j+1)
    rw [Nat.mul_add, Nat.mul_one] at h₂
    have hp := profile u (2*j)
    change Even (count u (2*j+1))
    rw [Nat.even_iff] at h₁ h₂ ⊢
    omega
  · rintro ⟨hr, hp⟩
    have hrec (u : K) (hn : u ≠ 0) (r : ℕ) : count u r = count u⁻¹ r := by
      cases r with
      | zero => simp [count]
      | succ m =>
        have eqR (j : ℕ) : R u j = R u⁻¹ j := finrank_range_sub_pow_eq_inv T hu hr u hn j
        have h₁ := profile u m
        have h₂ := profile u⁻¹ m
        rw [eqR, eqR, eqR] at h₁
        omega
    have hne := ne_zero_of_isUnit_piMap_jordan d a hu
    obtain ⟨τ, hτ, hsize, hlabel, hfix⟩ :=
      exists_reciprocal_involution (fun i => d i + 1) a hne hrec hp
    apply has_piMap_of_involutive A τ hτ
    · intro i hi; exact has_fixed_even _ _ (hfix i hi).1 (hfix i hi).2
    · intro i j hij _; subst j; exact has_reciprocal_pair (hne i) (hsize i).symm (hlabel i)

end SymplecticIsometry

namespace Module.End
open LinearMap SymplecticIsometry
open LinearMap (BilinForm)
variable {K V : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]

/-- **Invariant alternating forms in a Jordan basis.**
Let $A$ be an invertible operator over a field of characteristic different from two, with a
finite Jordan basis over that field. It preserves some nondegenerate alternating bilinear form
if and only if it is similar to its inverse and, at each of $1$ and $-1$ separately, the number
of blocks of each odd size is even. There is no multiplicity restriction at either sign on
blocks of even size.

Source: C. de Seguins Pazzis, *When does a linear map belong to at least one orthogonal or
symplectic group?*, Linear Algebra Appl. 436 (2012), no. 5, 1385–1405,
[DOI](https://doi.org/10.1016/j.laa.2011.08.035), read in
[arXiv:1008.4458v2, §1.2, Theorem 2(i)–(ii), p. 4](https://arxiv.org/pdf/1008.4458v2#page=4),
under the title *The union of all orthogonal or symplectic groups*. The source gives a matrix
criterion over an arbitrary field without assuming splitting. This is the split formulation
with a supplied basis in characteristic different from two. -/
public theorem exists_invariant_alternatingForm_iff_of_jordanBasis (A : (End K V)ˣ) {k : ℕ}
    (d : Fin k → ℕ) (a : Fin k → K) (b : Basis (Σ i, Fin (d i + 1)) K V)
    (h0 : ∀ i, (A : End K V) (b ⟨i, 0⟩) = a i • b ⟨i, 0⟩)
    (hs : ∀ i (j : Fin (d i)), (A : End K V) (b ⟨i, j.succ⟩) =
      a i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩) :
    (∃ B : BilinForm K V, B.IsAlt ∧ B.Nondegenerate ∧
      ∀ x y, B ((A : End K V) x) ((A : End K V) y) = B x y) ↔
      (∃ e : V ≃ₗ[K] V, ∀ x, e ((A : End K V) x) = (↑(A⁻¹) : End K V) (e x)) ∧
        ∀ u : K, (u = 1 ∨ u = -1) → ∀ r : ℕ, Odd r →
          Even (Nat.card {i : Fin k // a i = u ∧ d i + 1 = r}) := by
  obtain ⟨e, he⟩ := jordan_coordinates (A : End K V) d a b h0 hs
  let T := piMap fun i => J (d i + 1) (a i)
  have hu : IsUnit T := by
    have h : e.conjRingEquiv (A : End K V) = T := LinearMap.ext fun y => by
      change e ((A : End K V) (e.symm y)) = T y
      rw [he, e.apply_symm_apply]
    exact h ▸ A.isUnit.map e.conjRingEquiv.toMonoidHom
  rw [← rev_unit_iff]
  constructor
  · intro h
    obtain ⟨hr, hp⟩ := (block_criterion d a hu).mp (iso_push e he h)
    exact ⟨rev_push e.symm (transport_symm e he) hr, hp⟩
  · rintro ⟨hr, hp⟩
    exact iso_push e.symm (transport_symm e he)
      ((block_criterion d a hu).mpr ⟨rev_push e he hr, hp⟩)

/-- **Existence of a symplectic form preserved by a split automorphism.**
Let $A$ be invertible on a finite-dimensional space over a field of characteristic other than
two. Assume its characteristic polynomial splits over that field. Some nondegenerate alternating
bilinear form is preserved by $A$ exactly when $A$ is similar to its inverse and admits a Jordan
basis in which each odd block size has even multiplicity at each of $1$ and $-1$ separately.
This characterizes existence of a form, not conjugacy under a fixed symplectic group.

Source: C. de Seguins Pazzis, *When does a linear map belong to at least one orthogonal or
symplectic group?*, Linear Algebra Appl. 436 (2012), no. 5, 1385–1405,
[DOI](https://doi.org/10.1016/j.laa.2011.08.035), read in
[arXiv:1008.4458v2, §1.2, Theorem 2(i)–(ii), p. 4](https://arxiv.org/pdf/1008.4458v2#page=4).
The source does not assume splitting or exclude characteristic two; the split operator version
in characteristic other than two is derived here. -/
public theorem exists_invariant_alternatingForm_iff_of_charpoly_splits [FiniteDimensional K V]
    (A : (End K V)ˣ) (hsplit : (A : End K V).charpoly.Splits) :
    (∃ B : BilinForm K V, B.IsAlt ∧ B.Nondegenerate ∧
      ∀ x y, B ((A : End K V) x) ((A : End K V) y) = B x y) ↔
      (∃ e : V ≃ₗ[K] V, ∀ x, e ((A : End K V) x) = (↑(A⁻¹) : End K V) (e x)) ∧
        ∃ (k : ℕ) (d : Fin k → ℕ) (a : Fin k → K) (b : Basis (Σ i, Fin (d i + 1)) K V),
          (∀ i, (A : End K V) (b ⟨i, 0⟩) = a i • b ⟨i, 0⟩) ∧
          (∀ i (j : Fin (d i)), (A : End K V) (b ⟨i, j.succ⟩) =
            a i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩) ∧
          ∀ u : K, (u = 1 ∨ u = -1) → ∀ r : ℕ, Odd r →
            Even (Nat.card {i : Fin k // a i = u ∧ d i + 1 = r}) := by
  constructor
  · intro h
    obtain ⟨k, d, a, b, hz, hs, _⟩ := (A : End K V).exists_jordanBasis_of_charpoly_splits hsplit
    obtain ⟨hr, hp⟩ := (exists_invariant_alternatingForm_iff_of_jordanBasis A d a b hz hs).mp h
    exact ⟨hr, k, d, a, b, hz, hs, hp⟩
  · rintro ⟨hr, k, d, a, b, hz, hs, hp⟩
    exact (exists_invariant_alternatingForm_iff_of_jordanBasis A d a b hz hs).mpr ⟨hr, hp⟩

end Module.End
