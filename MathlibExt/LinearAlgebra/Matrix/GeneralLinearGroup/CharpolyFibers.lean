/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.CartanSplit
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Elements of `GL₂(F)` with a given characteristic polynomial

Counting lemmas over a finite field `F` with `q` elements, for the bound of Deligne and Serre on
semisimple subgroups of `GL₂(𝔽_ℓ)` with few characteristic polynomials:

* `Matrix.charpolyRev_fin_two`: `det(1 - X M) = 1 - tr(M) X + det(M) X²`, so `2 × 2` matrices
  with the same `det(1 - X M)` have the same trace and determinant;
* `Matrix.card_filter_trace_det_le`: at most `q² + q` matrices of `M₂(F)` have a given trace and
  determinant;
* `Matrix.GeneralLinearGroup.card_le_two_of_isCartanSubalgebra`: at most `2` elements of a Cartan
  subalgebra do;
* `Matrix.GeneralLinearGroup.card_le_two_mul_card_inf_of_le_normalizer`: for `q > 2`, a subgroup
  `G` of the normalizer of a Cartan subgroup `T` has `|G| ≤ 2 |G ∩ T|`;
* `Matrix.GeneralLinearGroup.card_filter_det_eq_le`: at most `2 |π(G)|` elements of a subgroup `G`
  have a given determinant, with `π(G)` the image of `G` in `GL₂(F)/Z`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), démonstration of Proposition 7.2, p. 524.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Matrix

section CommRing

variable {R : Type*} [CommRing R]

/-- **The reversed characteristic polynomial of a `2 × 2` matrix.** For a `2 × 2` matrix `M` over
a commutative ring `R`, `det(1 - X M) = 1 - tr(M) X + det(M) X²`. -/
theorem charpolyRev_fin_two (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpolyRev = 1 - C M.trace * X + C M.det * X ^ 2 := by
  rw [Matrix.charpolyRev, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), map_add, map_sub, map_mul]
  ring

/-- Two `2 × 2` matrices over a commutative ring `R` with the same reversed characteristic
polynomial `det(1 - X M)` have the same trace and determinant. -/
theorem trace_eq_and_det_eq_of_charpolyRev_eq {M M' : Matrix (Fin 2) (Fin 2) R}
    (h : M.charpolyRev = M'.charpolyRev) : M.trace = M'.trace ∧ M.det = M'.det := by
  rw [charpolyRev_fin_two, charpolyRev_fin_two] at h
  have h1 := congrArg (fun p => p.coeff 1) h
  have h2 := congrArg (fun p => p.coeff 2) h
  simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

end CommRing

variable {F : Type*} [Field F]

/- In a commutative ring without zero divisors, the roots of `X² - t X + d` lie in `{u₀, t - u₀}`
for any root `u₀`. -/
private theorem eq_or_eq_sub_of_mul_self {R : Type*} [CommRing R] [NoZeroDivisors R] {t d u₀ u : R}
    (h₀ : u₀ * u₀ = t * u₀ - d) (h : u * u = t * u - d) : u = u₀ ∨ u = t - u₀ := by
  have : (u - u₀) * (u - (t - u₀)) = 0 := by linear_combination h - h₀
  rcases mul_eq_zero.1 this with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (sub_eq_zero.1 h1)

/- The roots in `F` of `X² - t X + d` form a set of at most two elements. -/
private theorem card_filter_mul_self_le [Fintype F] [DecidableEq F] (t d : F) :
    (Finset.univ.filter fun u : F => u * u = t * u - d).card ≤ 2 := by
  by_cases hne : (Finset.univ.filter fun u : F => u * u = t * u - d).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
    calc _ ≤ ({u₀, t - u₀} : Finset F).card := Finset.card_le_card fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases eq_or_eq_sub_of_mul_self hu₀ hu with h | h <;> simp [h]
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; norm_num

/-- **Few matrices share a trace and a determinant.** Over a finite field with `q` elements, at most
`q² + q` matrices of `M₂(F)` have a given trace `t` and determinant `d`. Such a matrix is determined
by its diagonal entry `a`, which fixes the other one, and by the entry `b` above the diagonal: if
`b ≠ 0`, `b c = a (t - a) - d` fixes the entry `c` below it, giving at most `q (q - 1)` matrices;
if `b = 0`, then `a` is a root of `X² - t X + d`, so there are at most `2 q` of them, determined by
`a` and `c`. -/
theorem card_filter_trace_det_le [Fintype F] [DecidableEq F] (t d : F) :
    (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) F => M.trace = t ∧ M.det = d).card ≤
      Fintype.card F ^ 2 + Fintype.card F := by
  classical
  set S := Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) F => M.trace = t ∧ M.det = d
  set R := Finset.univ.filter fun u : F => u * u = t * u - d
  have hR : R.card ≤ 2 := card_filter_mul_self_le t d
  have hmem : ∀ M ∈ S, M 0 0 + M 1 1 = t ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 = d := fun M hM => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    rw [← Matrix.trace_fin_two, ← Matrix.det_fin_two]
    exact hM
  -- the matrices with `b = 0`
  have h1 : (S.filter fun M => M 0 1 = 0).card ≤ 2 * Fintype.card F := by
    calc _ ≤ (R ×ˢ (Finset.univ : Finset F)).card := by
          refine Finset.card_le_card_of_injOn (fun M => (M 0 0, M 1 0)) (fun M hM => ?_)
            (fun M hM M' hM' h => ?_)
          · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hM
            obtain ⟨ht, hd⟩ := hmem M hM.1
            rw [hM.2, zero_mul, sub_zero] at hd
            simp only [R, Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ,
              true_and, Set.mem_ofPred_eq, Finset.coe_univ, Set.mem_univ, and_true]
            linear_combination M 0 0 * ht - hd
          · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hM hM'
            simp only [Prod.mk.injEq] at h
            have h11 : M 1 1 = M' 1 1 := by
              linear_combination (hmem M hM.1).1 - (hmem M' hM'.1).1 - h.1
            ext i j
            fin_cases i <;> fin_cases j
            · exact h.1
            · simp [hM.2, hM'.2]
            · exact h.2
            · exact h11
      _ ≤ 2 * Fintype.card F := by
          rw [Finset.card_product, Finset.card_univ]
          exact Nat.mul_le_mul_right _ hR
  -- the matrices with `b ≠ 0`
  have h2 : (S.filter fun M => ¬ M 0 1 = 0).card ≤ Fintype.card F * (Fintype.card F - 1) := by
    calc _ ≤ ((Finset.univ : Finset F) ×ˢ (Finset.univ.erase (0 : F))).card := by
          refine Finset.card_le_card_of_injOn (fun M => (M 0 0, M 0 1)) (fun M hM => ?_)
            (fun M hM M' hM' h => ?_)
          · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hM
            simp [hM.2]
          · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hM hM'
            simp only [Prod.mk.injEq] at h
            obtain ⟨ht, hd⟩ := hmem M hM.1
            obtain ⟨ht', hd'⟩ := hmem M' hM'.1
            have h11 : M 1 1 = M' 1 1 := by linear_combination ht - ht' - h.1
            have h10 : M 1 0 = M' 1 0 := by
              have : M 0 1 * M 1 0 = M 0 1 * M' 1 0 := by
                rw [h.2] at hd ⊢
                linear_combination -hd + hd' + M' 1 1 * h.1 + M 0 0 * h11
              exact mul_left_cancel₀ hM.2 this
            ext i j
            fin_cases i <;> fin_cases j
            · exact h.1
            · exact h.2
            · exact h10
            · exact h11
      _ = Fintype.card F * (Fintype.card F - 1) := by
          rw [Finset.card_product, Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ]
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun M => M 0 1 = 0)]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 1 :=
    Nat.exists_eq_add_one_of_ne_zero Fintype.card_ne_zero
  calc _ ≤ 2 * Fintype.card F + Fintype.card F * (Fintype.card F - 1) := add_le_add h1 h2
    _ = Fintype.card F ^ 2 + Fintype.card F := by
        rw [hm, Nat.add_sub_cancel]
        ring

/-- **The centralizer of a non-scalar `2 × 2` matrix.** If `x ∈ M₂(F)` is not scalar and `y`
commutes with `x`, then `y = α + β x` for some `α, β ∈ F`. -/
theorem exists_eq_smul_one_add_smul_of_commute {x y : Matrix (Fin 2) (Fin 2) F}
    (hx : ∀ c : F, x ≠ algebraMap F _ c) (hxy : y * x = x * y) :
    ∃ α β : F, y = α • 1 + β • x := by
  have e00 := congrFun (congrFun hxy 0) 0
  have e01 := congrFun (congrFun hxy 0) 1
  have e10 := congrFun (congrFun hxy 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
  have hy : ∀ α β : F, (∀ i j, y i j = (α • (1 : Matrix (Fin 2) (Fin 2) F) + β • x) i j) →
      ∃ α β : F, y = α • 1 + β • x := fun α β h => ⟨α, β, Matrix.ext h⟩
  by_cases hb : x 0 1 = 0
  · by_cases hc : x 1 0 = 0
    · have hae : x 0 0 ≠ x 1 1 := by
        intro h
        apply hx (x 0 0)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one, hb, hc, h]
      have hae' : x 0 0 - x 1 1 ≠ 0 := sub_ne_zero.2 hae
      have hq : y 0 1 = 0 := by
        have : y 0 1 * (x 0 0 - x 1 1) = 0 := by
          linear_combination -e01 + (y 0 0 - y 1 1) * hb
        exact (mul_eq_zero.1 this).resolve_right hae'
      have hr : y 1 0 = 0 := by
        have : y 1 0 * (x 0 0 - x 1 1) = 0 := by
          linear_combination e10 + (y 0 0 - y 1 1) * hc
        exact (mul_eq_zero.1 this).resolve_right hae'
      refine hy (y 0 0 - (y 0 0 - y 1 1) / (x 0 0 - x 1 1) * x 0 0)
        ((y 0 0 - y 1 1) / (x 0 0 - x 1 1)) fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [hb, hc, hq, hr]
      field_simp
      ring
    · refine hy (y 0 0 - y 1 0 / x 1 0 * x 0 0) (y 1 0 / x 1 0) fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
      · linear_combination e00
      · linear_combination e10
  · refine hy (y 0 0 - y 0 1 / x 0 1 * x 0 0) (y 0 1 / x 0 1) fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
    · linear_combination -e00
    · linear_combination -e01

end Matrix

namespace Matrix.GeneralLinearGroup

variable {F : Type*} [Field F]

/- Over a finite field, at most `2` non-scalar elements of a Cartan subalgebra `A` of `M₂(F)` have a
given trace and determinant. -/
private theorem card_le_two_of_forall_not_scalar [Finite F]
    {A : Subalgebra F (Matrix (Fin 2) (Fin 2) F)} (hA : Matrix.IsCartanSubalgebra A) (t d : F)
    (S : Finset (Matrix (Fin 2) (Fin 2) F))
    (hS : ∀ y ∈ S, y ∈ A ∧ y.trace = t ∧ y.det = d ∧ ∀ c : F, y ≠ algebraMap F _ c) :
    S.card ≤ 2 := by
  classical
  have := Fintype.ofFinite F
  have hc := hA.1
  let _ : CommRing A := { (inferInstance : Ring A) with
    mul_comm := fun a b => Subtype.ext (hc a a.2 b b.2) }
  have hroot : ∀ y (hy : y ∈ S), (⟨y, (hS y hy).1⟩ : A) * ⟨y, (hS y hy).1⟩ =
      algebraMap F A t * ⟨y, (hS y hy).1⟩ - algebraMap F A d := fun y hy => by
    apply Subtype.ext
    have h := mul_self_eq_trace_smul_sub_det_smul y
    rw [(hS y hy).2.1, (hS y hy).2.2.1] at h
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, h, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Subalgebra.coe_smul, Subalgebra.coe_one]
  rcases hA.nonempty_algEquiv_prod_or_isField with ⟨⟨φ⟩⟩ | hF
  · set R := Finset.univ.filter fun u : F => u * u = t * u - d
    have hR := card_filter_mul_self_le t d
    set ψ : Matrix (Fin 2) (Fin 2) F → F × F := fun y =>
      if hy : y ∈ A then φ ⟨y, hy⟩ else 0
    have hinj : Set.InjOn ψ S := fun y hy z hz h => by
      simp only [ψ, (hS y hy).1, (hS z hz).1, ↓reduceDIte] at h
      exact congrArg Subtype.val (φ.injective h)
    have hmaps : ∀ y ∈ S, ψ y ∈ R.offDiag := fun y hy => by
      have h := congrArg φ (hroot y hy)
      simp only [map_mul, map_sub, AlgEquiv.commutes, Prod.algebraMap_apply] at h
      simp only [ψ, (hS y hy).1, ↓reduceDIte, Finset.mem_offDiag, Finset.mem_filter,
        Finset.mem_univ, true_and, R]
      refine ⟨congrArg Prod.fst h, congrArg Prod.snd h, fun huv => ?_⟩
      apply (hS y hy).2.2.2 (φ ⟨y, (hS y hy).1⟩).1
      have : φ ⟨y, (hS y hy).1⟩ = φ (algebraMap F A (φ ⟨y, (hS y hy).1⟩).1) := by
        rw [AlgEquiv.commutes]
        exact Prod.ext rfl huv.symm
      exact congrArg Subtype.val (φ.injective this)
    calc S.card ≤ R.offDiag.card := Finset.card_le_card_of_injOn ψ hmaps hinj
      _ = R.card * R.card - R.card := Finset.offDiag_card R
      _ ≤ 2 := by interval_cases R.card <;> norm_num
  · have hnzd : NoZeroDivisors A := by
      refine ⟨fun {a b} hab => ?_⟩
      by_cases ha : a = 0
      · exact Or.inl ha
      · obtain ⟨a', ha'⟩ := hF.mul_inv_cancel ha
        refine Or.inr ?_
        calc b = a' * a * b := by rw [mul_comm a' a, ha', one_mul]
          _ = 0 := by rw [mul_assoc, hab, mul_zero]
    by_cases hne : S.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      calc S.card ≤ ({y₀, t • 1 - y₀} : Finset (Matrix (Fin 2) (Fin 2) F)).card :=
            Finset.card_le_card fun z hz => by
              rcases eq_or_eq_sub_of_mul_self (hroot y₀ hy₀) (hroot z hz) with h | h
              · have : z = y₀ := congrArg Subtype.val h
                simp [this]
              · have : z = t • 1 - y₀ := by
                  have := congrArg Subtype.val h
                  simpa only [Subalgebra.coe_sub, Algebra.algebraMap_eq_smul_one,
                    Subalgebra.coe_smul, Subalgebra.coe_one] using this
                simp [this]
        _ ≤ 2 := Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; norm_num

/- In a Cartan subalgebra of `M₂(F)`, only `0` squares to `0`: it is a field, or isomorphic to
`F × F`. -/
private theorem eq_zero_of_mul_self_eq_zero_of_isCartanSubalgebra
    {A : Subalgebra F (Matrix (Fin 2) (Fin 2) F)} (hA : Matrix.IsCartanSubalgebra A)
    {w : Matrix (Fin 2) (Fin 2) F} (hw : w ∈ A) (h : w * w = 0) : w = 0 := by
  have hc := hA.1
  let _ : CommRing A := { (inferInstance : Ring A) with
    mul_comm := fun a b => Subtype.ext (hc a a.2 b b.2) }
  have h' : (⟨w, hw⟩ : A) * ⟨w, hw⟩ = 0 := Subtype.ext h
  suffices (⟨w, hw⟩ : A) = 0 from congrArg Subtype.val this
  rcases hA.nonempty_algEquiv_prod_or_isField with ⟨⟨φ⟩⟩ | hF
  · have h2 := congrArg φ h'
    rw [map_mul, map_zero] at h2
    apply φ.injective
    rw [map_zero]
    exact Prod.ext (mul_self_eq_zero.1 (congrArg Prod.fst h2))
      (mul_self_eq_zero.1 (congrArg Prod.snd h2))
  · by_contra hne
    obtain ⟨a', ha'⟩ := hF.mul_inv_cancel hne
    have : (⟨w, hw⟩ : A) = 0 := by
      calc (⟨w, hw⟩ : A) = a' * ⟨w, hw⟩ * ⟨w, hw⟩ := by rw [mul_comm a' _, ha', one_mul]
        _ = 0 := by rw [mul_assoc, h', mul_zero]
    exact hne this

/-- **Few elements of a Cartan subalgebra share a trace and a determinant.** Over a finite field,
at most `2` elements of a Cartan subalgebra `A` of `M₂(F)` have a given trace `t` and determinant
`d`. If one of them is a scalar `c`, then `t = 2 c` and `d = c²`, and by Cayley–Hamilton every other
one `y` has `(y - c)² = 0` with `y - c ∈ A`, so `y = c`, as `A` is a field or isomorphic to `F × F`.
Otherwise, if `A` is a field, each is one of the at most `2` roots of `X² - t X + d` in `A`; if
`A ≅ F × F`, each is a pair of distinct roots of `X² - t X + d` in `F`. -/
theorem card_le_two_of_isCartanSubalgebra [Finite F]
    {A : Subalgebra F (Matrix (Fin 2) (Fin 2) F)} (hA : Matrix.IsCartanSubalgebra A) (t d : F)
    (S : Finset (Matrix (Fin 2) (Fin 2) F)) (hS : ∀ y ∈ S, y ∈ A ∧ y.trace = t ∧ y.det = d) :
    S.card ≤ 2 := by
  classical
  by_cases hsc : ∃ y ∈ S, ∃ c : F, y = algebraMap F _ c
  · obtain ⟨y₀, hy₀, c, hc⟩ := hsc
    have ht : t = c + c := by
      rw [← (hS y₀ hy₀).2.1, hc, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      push_cast; ring
    have hd : d = c * c := by
      rw [← (hS y₀ hy₀).2.2, hc, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one,
        Fintype.card_fin]
      ring
    have key : ∀ z ∈ S, z = algebraMap F _ c := by
      intro z hz
      have hCH := mul_self_eq_trace_smul_sub_det_smul z
      rw [(hS z hz).2.1, (hS z hz).2.2, ht, hd] at hCH
      have hw : z - algebraMap F _ c ∈ A := sub_mem (hS z hz).1 (Subalgebra.algebraMap_mem _ c)
      have h0 : (z - algebraMap F _ c) * (z - algebraMap F _ c) = 0 := by
        rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, mul_sub, hCH, smul_mul_assoc,
          one_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, smul_smul, add_smul, mul_smul]
        abel
      exact sub_eq_zero.1 (eq_zero_of_mul_self_eq_zero_of_isCartanSubalgebra hA hw h0)
    calc S.card ≤ ({algebraMap F _ c} : Finset (Matrix (Fin 2) (Fin 2) F)).card :=
          Finset.card_le_card fun z hz => Finset.mem_singleton.2 (key z hz)
      _ ≤ 2 := by rw [Finset.card_singleton]; norm_num
  · simp only [not_exists, not_and] at hsc
    exact card_le_two_of_forall_not_scalar hA t d S fun y hy =>
      ⟨(hS y hy).1, (hS y hy).2.1, (hS y hy).2.2, hsc y hy⟩

/-- **A Cartan subgroup contains a non-scalar element.** If `F` is finite with more than `2`
elements, a Cartan subgroup `A^×` of `GL₂(F)` has an element that is not a scalar matrix: for a
non-scalar `x ∈ A`, `det(x + c) = c² + tr(x) c + det(x)` vanishes for at most `2` values of `c`. -/
theorem exists_mem_cartan_not_scalar [Fintype F] (hF : 2 < Fintype.card F)
    {A : Subalgebra F (Matrix (Fin 2) (Fin 2) F)} (hA : Matrix.IsCartanSubalgebra A) :
    ∃ u ∈ A.toSubsemiring.toSubmonoid.units, ∀ c : F,
      (u : Matrix (Fin 2) (Fin 2) F) ≠ algebraMap F _ c := by
  classical
  obtain ⟨x, hxA, hx⟩ : ∃ x ∈ A, ∀ c : F, x ≠ algebraMap F _ c := by
    by_contra! h
    have hle : Subalgebra.toSubmodule A ≤ Subalgebra.toSubmodule (⊥ : Subalgebra F _) :=
      fun y hy => by
        obtain ⟨c, hc⟩ := h y hy
        rw [hc]
        exact Subalgebra.algebraMap_mem _ c
    have := Submodule.finrank_mono hle
    rw [Subalgebra.finrank_toSubmodule, Subalgebra.finrank_toSubmodule, hA.2.2,
      Subalgebra.finrank_bot] at this
    omega
  -- a value of `c` with `det (x + c) ≠ 0`
  have hroots := card_filter_mul_self_le (-x.trace) x.det
  obtain ⟨c, hc⟩ : ∃ c : F, ¬ (c * c = -x.trace * c - x.det) := by
    by_contra! h
    have : (Finset.univ.filter fun u : F => u * u = -x.trace * u - x.det) = Finset.univ :=
      Finset.filter_true_of_mem fun u _ => h u
    rw [this, Finset.card_univ] at hroots
    omega
  set y := x + algebraMap F _ c
  have hdet : y.det = c * c + x.trace * c + x.det := by
    simp only [y, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  have hdet0 : y.det ≠ 0 := by
    rw [hdet]
    intro h
    exact hc (by linear_combination h)
  have hyA : y ∈ A := add_mem hxA (Subalgebra.algebraMap_mem _ c)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero y hdet0, ?_, fun c' h => ?_⟩
  · rw [Submonoid.mem_units_iff]
    refine ⟨hyA, ?_⟩
    have hinv : (y.det)⁻¹ • (y.trace • 1 - y) ∈ A :=
      Subalgebra.smul_mem _ (sub_mem (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _) hyA) _
    have hval : ((Matrix.GeneralLinearGroup.mkOfDetNeZero y hdet0)⁻¹ : GL (Fin 2) F) =
        (y.det)⁻¹ • (y.trace • 1 - y) := by
      rw [Matrix.coe_units_inv]
      change y⁻¹ = _
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, mul_one,
        mul_self_eq_trace_smul_sub_det_smul, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hdet0,
        one_smul]
    rw [hval]
    exact hinv
  · apply hx (c' - c)
    have : y = algebraMap F _ c' := h
    simp only [y] at this
    rw [map_sub, ← this]
    abel

/-- **Normalizers of Cartan subgroups.** If `F` is finite with more than `2` elements, `T` is a
Cartan subgroup of `GL₂(F)` and `G ≤ N(T)`, then `|G| ≤ 2 |G ∩ T|`. Conjugation by `g ∈ G` sends a
non-scalar `x ∈ T` to an element of `T` with the trace and determinant of `x`, of which there are
at most `2` (`card_le_two_of_isCartanSubalgebra`). And `g x g⁻¹ = g' x g'⁻¹` forces `g'⁻¹ g` to
commute with `x`, hence to lie in `T` (`exists_eq_smul_one_add_smul_of_commute`). -/
theorem card_le_two_mul_card_inf_of_le_normalizer [Fintype F]
    (hF : 2 < Fintype.card F) {T : Subgroup (GL (Fin 2) F)} (hT : IsCartanSubgroup T)
    {G : Subgroup (GL (Fin 2) F)} (hG : G ≤ Subgroup.normalizer (T : Set (GL (Fin 2) F))) :
    Nat.card G ≤ 2 * Nat.card (G ⊓ T : Subgroup (GL (Fin 2) F)) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hT
  obtain ⟨u, huT, hu⟩ := exists_mem_cartan_not_scalar hF hA
  set x : Matrix (Fin 2) (Fin 2) F := (u : Matrix (Fin 2) (Fin 2) F)
  set f : GL (Fin 2) F → Matrix (Fin 2) (Fin 2) F := fun g => ((g * u * g⁻¹ : GL (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F)
  set s := Finset.univ.filter fun g : GL (Fin 2) F => g ∈ G
  have hcardG : Nat.card G = s.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcardGT : Nat.card (G ⊓ A.toSubsemiring.toSubmonoid.units : Subgroup (GL (Fin 2) F)) =
      (Finset.univ.filter fun g : GL (Fin 2) F =>
        g ∈ (G ⊓ A.toSubsemiring.toSubmonoid.units : Subgroup (GL (Fin 2) F))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- the image has at most two elements
  have himage : (s.image f).card ≤ 2 := by
    refine card_le_two_of_isCartanSubalgebra hA x.trace x.det _ fun y hy => ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hmem : g * u * g⁻¹ ∈ A.toSubsemiring.toSubmonoid.units :=
      (Subgroup.mem_normalizer_iff.1 (hG hg) u).1 huT
    refine ⟨((Submonoid.mem_units_iff _ _).1 hmem).1, ?_, ?_⟩
    · simp only [f, Units.val_mul]
      rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · simp only [f, Units.val_mul, Matrix.det_mul]
      rw [mul_comm (Matrix.det (g : Matrix (Fin 2) (Fin 2) F)), mul_assoc, ← Matrix.det_mul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, mul_one]
  -- each fiber injects into `G ∩ T`
  have hfiber : ∀ b ∈ s.image f, (s.filter fun g => f g = b).card ≤
      Nat.card (G ⊓ A.toSubsemiring.toSubmonoid.units : Subgroup (GL (Fin 2) F)) := by
    intro b hb
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hb
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hg₀
    rw [hcardGT]
    refine Finset.card_le_card_of_injOn (fun g => g₀⁻¹ * g) (fun g hg => ?_)
      (fun g _ g' _ h => mul_left_cancel h)
    simp only [s, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hg
    obtain ⟨hgG, hfg⟩ := hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Subgroup.mem_inf]
    refine ⟨G.mul_mem (G.inv_mem hg₀) hgG, ?_⟩
    -- `g₀⁻¹ g` commutes with `x`
    have hcomm : ∀ h : GL (Fin 2) F, h * u * h⁻¹ = u →
        (h : Matrix (Fin 2) (Fin 2) F) ∈ A := fun h hh => by
      have hxy : (h : Matrix (Fin 2) (Fin 2) F) * x = x * h := by
        have := congrArg (fun k : GL (Fin 2) F => ((k * h : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F)) hh
        simpa [mul_assoc] using this
      obtain ⟨α, β, hαβ⟩ := exists_eq_smul_one_add_smul_of_commute hu hxy
      rw [hαβ]
      exact add_mem (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
        (Subalgebra.smul_mem _ ((Submonoid.mem_units_iff _ _).1 huT).1 _)
    have hk : (g₀⁻¹ * g) * u * (g₀⁻¹ * g)⁻¹ = u := by
      have h1 : g * u * g⁻¹ = g₀ * u * g₀⁻¹ := Units.ext hfg
      calc (g₀⁻¹ * g) * u * (g₀⁻¹ * g)⁻¹ = g₀⁻¹ * (g * u * g⁻¹) * g₀ := by group
        _ = u := by rw [h1]; group
    rw [Submonoid.mem_units_iff]
    refine ⟨hcomm _ hk, ?_⟩
    refine hcomm _ ?_
    calc (g₀⁻¹ * g)⁻¹ * u * (g₀⁻¹ * g)⁻¹⁻¹ =
        (g₀⁻¹ * g)⁻¹ * ((g₀⁻¹ * g) * u * (g₀⁻¹ * g)⁻¹) * (g₀⁻¹ * g)⁻¹⁻¹ := by rw [hk]
      _ = u := by group
  rw [hcardG]
  calc s.card ≤ Nat.card (G ⊓ A.toSubsemiring.toSubmonoid.units : Subgroup (GL (Fin 2) F)) *
        (s.image f).card := Finset.card_le_mul_card_image s _ hfiber
    _ ≤ Nat.card (G ⊓ A.toSubsemiring.toSubmonoid.units : Subgroup (GL (Fin 2) F)) * 2 :=
        Nat.mul_le_mul_left _ himage
    _ = _ := mul_comm _ _

/-- **Few elements of a subgroup share a determinant, when its image in `PGL₂` is small.** For a
subgroup `G` of `GL₂(F)` over a finite field, at most `2 |π(G)|` elements of `G` have a given
determinant, with `π : GL₂(F) → GL₂(F)/Z` the quotient by the center: the fiber is empty or is a
coset of the determinant-one subgroup of `G`, and two of its elements with the same image in
`GL₂(F)/Z` differ by a scalar `λ` with `λ² = 1`, so by `±1`. -/
theorem card_filter_det_eq_le [Fintype F] [DecidableEq F] (G : Subgroup (GL (Fin 2) F))
    [DecidablePred (· ∈ G)] (δ : F) :
    (Finset.univ.filter fun g : GL (Fin 2) F =>
        g ∈ G ∧ (g : Matrix (Fin 2) (Fin 2) F).det = δ).card ≤
      2 * Nat.card (G.map (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) F)))) := by
  classical
  set π := QuotientGroup.mk' (Subgroup.center (GL (Fin 2) F))
  set K := Finset.univ.filter fun g : GL (Fin 2) F =>
    g ∈ G ∧ (g : Matrix (Fin 2) (Fin 2) F).det = 1
  -- central elements of determinant `1` are `±1`
  have hcen : ∀ z : GL (Fin 2) F, z ∈ Subgroup.center (GL (Fin 2) F) →
      (z : Matrix (Fin 2) (Fin 2) F).det = 1 → z = 1 ∨ z = -1 := fun z hz hdet => by
    obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
    rw [← hc, Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
    have : (c - 1) * (c + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.1 this with h | h
    · left
      ext i j
      rw [← hc, Matrix.scalar_apply, show c = 1 by linear_combination h]
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    · right
      ext i j
      rw [← hc, Matrix.scalar_apply, show c = -1 by linear_combination h]
      simp only [Matrix.diagonal_apply, Units.val_neg, Units.val_one, Matrix.neg_apply,
        Matrix.one_apply]
      split_ifs <;> simp
  -- `|K| ≤ 2 |π(G)|`
  have hK : K.card ≤ 2 * Nat.card (G.map π) := by
    have hfib : ∀ b ∈ K.image π, (K.filter fun k => π k = b).card ≤ 2 := by
      intro b hb
      obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.1 hb
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hk₀
      calc _ ≤ ({1, -1} : Finset (GL (Fin 2) F)).card := by
            refine Finset.card_le_card_of_injOn (fun k => k₀⁻¹ * k) (fun k hk => ?_)
              (fun k _ k' _ h => mul_left_cancel h)
            simp only [K, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_ofPred_eq] at hk
            obtain ⟨⟨-, hdk⟩, hπ⟩ := hk
            have hz : k₀⁻¹ * k ∈ Subgroup.center (GL (Fin 2) F) := by
              have := (QuotientGroup.eq (s := Subgroup.center (GL (Fin 2) F))).1 hπ.symm
              exact this
            have hd : ((k₀⁻¹ * k : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = 1 := by
              rw [Units.val_mul, Matrix.det_mul, hdk, mul_one, Matrix.coe_units_inv,
                Matrix.det_nonsing_inv, hk₀.2, Ring.inverse_one]
            rcases hcen _ hz hd with h | h <;> simp [h]
        _ ≤ 2 := Finset.card_le_two
    calc K.card ≤ 2 * (K.image π).card := Finset.card_le_mul_card_image K 2 hfib
      _ ≤ 2 * Nat.card (G.map π) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          refine Finset.card_le_card fun b hb => ?_
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hb
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Subgroup.mem_map_of_mem π hk.1
  by_cases hne : (Finset.univ.filter fun g : GL (Fin 2) F =>
      g ∈ G ∧ (g : Matrix (Fin 2) (Fin 2) F).det = δ).Nonempty
  · obtain ⟨g₀, hg₀⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₀
    refine le_trans (Finset.card_le_card_of_injOn (fun g => g₀⁻¹ * g) (fun g hg => ?_)
      (fun g _ g' _ h => mul_left_cancel h)) hK
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg
    simp only [K, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨G.mul_mem (G.inv_mem hg₀.1) hg.1, ?_⟩
    have hδ : δ ≠ 0 := by
      rw [← hg₀.2]; exact (Matrix.GeneralLinearGroup.det g₀).ne_zero
    rw [Units.val_mul, Matrix.det_mul, Matrix.coe_units_inv, Matrix.det_nonsing_inv, hg₀.2, hg.2,
      Ring.inverse_eq_inv', inv_mul_cancel₀ hδ]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

end Matrix.GeneralLinearGroup

end
