/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Polynomial.Eisenstein.AdjoinRoot
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.Tactic

/-!
# Relative trace ideals in the sparse Lubin–Tate tower
-/

namespace IsDiscreteValuationRing
open Polynomial IsLocalRing Algebra Module
open scoped nonZeroDivisors
private noncomputable def stage {A : Type*} [CommRing A] (π : A) (q : ℕ) : ℕ → A[X]
  | 0 => X
  | j + 1 => C π * stage π q j + (stage π q j) ^ q

private lemma degrees {A : Type*} [CommRing A] [IsDomain A] (π : A) (q : ℕ) (hq : 2 ≤ q)
    (j : ℕ) :
    (stage π q j).Monic ∧ (stage π q j).natDegree = q ^ j ∧ (stage π q j).coeff 0 = 0 := by
  induction j with
  | zero => simp [stage]
  | succ j ih =>
    obtain ⟨m, d, z⟩ := ih; have pos : 0 < q ^ j := pow_pos (by omega) _
    have lt : (C π * stage π q j).natDegree < ((stage π q j) ^ q).natDegree :=
      lt_of_le_of_lt (natDegree_C_mul_le ..) (by rw [m.natDegree_pow, d]; nlinarith)
    exact
      ⟨(m.pow q).add_of_right (degree_lt_degree lt),
        (natDegree_add_eq_right_of_natDegree_lt lt).trans
          (by rw [m.natDegree_pow, d, pow_succ, mul_comm]),
        by
        rw [coeff_zero_eq_eval_zero] at z ⊢
        simp [stage, z, zero_pow (by omega : q ≠ 0)]⟩

private lemma mapZero {A S : Type*} [CommRing A] [CommRing S] (π : A) (q j : ℕ)
    (ρ : A →+* S) (z : ρ π = 0) : (stage π q j).map ρ = X ^ (q ^ j) := by
  induction j with
  | zero => simp [stage]
  | succ j ih =>
    simp only [stage, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, z, C_0, zero_mul, zero_add, ih, ← pow_mul, pow_succ]

private lemma eisen {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (π x : A) (q h : ℕ) (hq : 2 ≤ q) (np : π ∈ maximalIdeal A) (ux : Irreducible x) :
    let f := stage π q h - C x
    f.Monic ∧ f.natDegree = q ^ h ∧ f.IsEisensteinAt (maximalIdeal A) := by
  intro f; obtain ⟨m, d, z⟩ := degrees π q hq h
  have pos : 0 < q ^ h := pow_pos (by omega) _
  have mf : f.Monic :=
    m.sub_of_left
      (lt_of_le_of_lt degree_C_le (by rw [← natDegree_pos_iff_degree_pos, d]; exact pos))
  have df : f.natDegree = q ^ h := natDegree_sub_C.trans d
  have xz : residue A x = 0 := (residue_eq_zero_iff _).mpr ux.not_isUnit
  have fm : f.map (residue A) = X ^ (q ^ h) := by
    simp only [f, Polynomial.map_sub, mapZero π q h _ ((residue_eq_zero_iff _).mpr np),
      Polynomial.map_C, xz, C_0, sub_zero]
  refine ⟨mf, df, ⟨by rw [mf.leadingCoeff]; exact Ideal.one_notMem _, ?_, ?_⟩⟩
  · intro n hn; rw [df] at hn
    rw [← residue_eq_zero_iff, ← coeff_map, fm, coeff_X_pow, ite_eq_right hn.ne]
  · rw [ux.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      show f.coeff 0 = -x by
    simp [f, z], dvd_neg, ← pow_one x]
    simpa only [pow_one] using
      (fun h : x ^ 2 ∣ x ^ 1 =>
        (by decide : ¬2 ≤ 1) ((pow_dvd_pow_iff ux.ne_zero ux.not_isUnit).mp h))

private lemma errorTerm {R : Type*} [CommRing R] (π y : R) (q t : ℕ) (hq : 2 ≤ q) :
    π * y ∣ (stage π q t).eval y - y ^ (q ^ t) := by
  induction t with
  | zero => simp [stage]
  | succ j ih =>
    let z := (stage π q j).eval y
    have e : y ∣ z := by
      obtain ⟨a, ha⟩ := ih; change z - y ^ _ = π * y * a at ha
      rw [show z = π * y * a + y ^ (q ^ j) by
      linear_combination ha]
      exact
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
          (dvd_pow_self _ (pow_ne_zero _ (by omega)))
    change π * y ∣ (C π * stage π q j + stage π q j ^ q).eval y - y ^ (q ^ (j + 1))
    simp only [eval_add, eval_mul, eval_C, eval_pow, pow_succ, pow_mul]
    change π * y ∣ π * z + z ^ q - (y ^ (q ^ j)) ^ q; rw [add_sub_assoc]
    exact dvd_add (mul_dvd_mul_left _ e) (ih.trans (sub_dvd_pow_sub_pow ..))

private lemma elementError {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (π : A)
    (y : B) (q j : ℕ) : aeval y (stage π q j) = (stage (algebraMap A B π) q j).eval y := by
  induction j with
  | zero => simp [stage]
  | succ j ih => simp [stage, ih]

private lemma nearOne {R : Type*} [CommRing R] [IsLocalRing R] (y c : R)
    (ny : y ∈ maximalIdeal R) : IsUnit (1 + y * c) :=
  (residue_ne_zero_iff_isUnit _).mp
    (by
      rw [map_add, map_one, map_mul, (residue_eq_zero_iff y).mpr ny, zero_mul, add_zero]
      exact one_ne_zero)

private lemma firstAssoc {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (π x : A) (q s : ℕ) (hq : 2 ≤ q) (ux : Irreducible x)
    (pr : (stage π q s).eval x ^ (q - 1) = -π) : Associated π (x ^ ((q - 1) * q ^ s)) := by
  have e :=
    (errorTerm π x q s hq).trans
      (sub_dvd_pow_sub_pow ((stage π q s).eval x) (x ^ (q ^ s)) (q - 1))
  obtain ⟨b, hb⟩ := e; rw [pr, ← pow_mul, Nat.mul_comm (q ^ s)] at hb
  let u := -(1 + x * b); have hu : IsUnit u := (nearOne x b ux.not_isUnit).neg
  exact ⟨hu.unit, by change π * u = _; dsimp [u]; linear_combination hb⟩

private lemma derivAssoc {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B]
    [Algebra A B] (π : A) (q h : ℕ) (hq : 2 ≤ q) (div : π ∣ (q : A)) (y : B)
    (ny : y ∈ maximalIdeal B) :
    Associated (aeval y (stage π q h).derivative) ((algebraMap A B π) ^ h) := by
  let b := algebraMap A B π
  have mem (i : ℕ) : aeval y (stage π q i) ∈ maximalIdeal B := by
    induction i with
    | zero => simpa [stage] using ny
    | succ i ih =>
      simp only [stage, map_add, map_mul, map_pow, aeval_C]
      exact
        (maximalIdeal B).add_mem ((maximalIdeal B).mul_mem_left _ ih)
          (Ideal.pow_mem_of_mem _ ih _ (by omega))
  obtain ⟨c, hc⟩ := div
  have qb : (q : B) = b * algebraMap A B c := by
    simpa only [map_natCast, map_mul] using congrArg (algebraMap A B) hc
  induction h with
  | zero => simp [stage]
  | succ i ih =>
    let z := aeval y (stage π q i)
    have nz : z ^ (q - 1) ∈ maximalIdeal B := Ideal.pow_mem_of_mem _ (mem i) _ (by omega)
    have a : Associated (b + (q : B) * z ^ (q - 1)) b := by
      rw [qb, mul_assoc, ← mul_one_add]
      exact
        associated_mul_unit_left _ _
          (by rw [mul_comm (algebraMap A B c)]; exact nearOne _ _ nz)
    have d :
      aeval y (stage π q (i + 1)).derivative =
        (b + (q : B) * z ^ (q - 1)) * aeval y (stage π q i).derivative := by
      simp only [stage, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
        map_add, map_mul, aeval_C, map_natCast, map_pow, b, z]
      ring
    rw [d, pow_succ']; exact a.mul_mul ih

private lemma monomial {B L : Type*} [CommRing B] [IsDomain B] [Field L] [Algebra B L]
    [IsFractionRing B L] (x y δ : B) (e D : ℕ) (yn : y ≠ 0) (ex : Associated x (y ^ e))
    (de : Associated δ (y ^ D)) (i j k : ℤ) (le : 0 ≤ (e : ℤ) * i + D * j + k) :
    ∃ b : B,
      algebraMap B L b =
        (algebraMap B L x) ^ i * (algebraMap B L δ) ^ j * (algebraMap B L y) ^ k := by
  let f := algebraMap B L; obtain ⟨u, hu⟩ := ex.symm; obtain ⟨v, hv⟩ := de.symm
  let Y := f y
  have nz : Y ≠ 0 := fun z =>
    yn ((IsFractionRing.injective B L) (z.trans (map_zero _).symm))
  have powU (u : Bˣ) (i : ℤ) : f ((u ^ i).val) = (f u.val) ^ i := by
    have h := congrArg Units.val (map_zpow (Units.map f.toMonoidHom) u i)
    exact h.trans (Units.val_zpow_eq_zpow_val ..)
  let a : ℤ := (e : ℤ) * i + D * j + k
  refine ⟨(u ^ i).val * (v ^ j).val * y ^ a.toNat, ?_⟩
  change f _ = f x ^ i * f δ ^ j * Y ^ k; rw [← hu, ← hv]
  simp only [map_mul, map_pow, powU, mul_zpow]
  change
    (f u.val) ^ i * (f v.val) ^ j * Y ^ a.toNat =
      (Y ^ e) ^ i * (f u.val) ^ i * ((Y ^ D) ^ j * (f v.val) ^ j) * Y ^ k
  rw [← zpow_natCast Y a.toNat, Int.toNat_of_nonneg le, ← zpow_natCast Y e, ←
    zpow_natCast Y D, ← zpow_mul, ← zpow_mul]
  rw [zpow_add₀ nz, zpow_add₀ nz]; ring

private lemma ranges {A B K L : Type*} [CommRing A] [CommRing B] [IsDomain B] [Field K]
    [Field L] [Algebra A K] [Algebra A B] [Algebra A L] [Algebra K L] [Algebra B L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing B L] [IsFractionRing A K]
    (x : A) (y δ : B) (e D : ℕ) (ep : 0 < e) (xn : algebraMap A K x ≠ 0) (yn : y ≠ 0)
    (dn : δ ≠ 0) (ex : Associated (algebraMap A B x) (y ^ e)) (de : Associated δ (y ^ D))
    (int :
      ∀ b : B,
        ∃ a : A, algebraMap A K a = trace K L (algebraMap B L b / algebraMap B L δ))
    (one : trace K L ((algebraMap B L y) ^ (e - 1) / algebraMap B L δ) = 1) (r : ℤ) :
    let t := (r + (D : ℤ)) / (e : ℤ)
    let X := algebraMap A K x
    let Y := algebraMap B L y
    let d := algebraMap B L δ
    let w := algebraMap K L (X ^ t) * Y ^ (e - 1) / d
    trace K L '' (FractionalIdeal.spanSingleton B⁰ (Y ^ r) : Set L) =
        (FractionalIdeal.spanSingleton A⁰ (X ^ t) : Set K) ∧
      w ∈ FractionalIdeal.spanSingleton B⁰ (Y ^ r) ∧ trace K L w = X ^ t := by
  intro t X Y d w
  have nz : Y ≠ 0 :=
    (map_ne_zero_iff (algebraMap B L) (IsFractionRing.injective B L)).mpr yn
  have nd : d ≠ 0 :=
    (map_ne_zero_iff (algebraMap B L) (IsFractionRing.injective B L)).mpr dn
  have comp : algebraMap B L (algebraMap A B x) = algebraMap K L X :=
    (IsScalarTower.algebraMap_apply A B L x).symm.trans
      (IsScalarTower.algebraMap_apply A K L x)
  have mem (i j k : ℤ) (le : 0 ≤ (e : ℤ) * i + D * j + k) :
    ∃ b : B, algebraMap B L b = algebraMap K L (X ^ i) * d ^ j * Y ^ k := by
    obtain ⟨b, h⟩ := monomial (L := L) _ y δ e D yn ex de i j k le
    exact ⟨b, by rwa [comp, ← map_zpow₀] at h⟩
  have lo := Int.ediv_mul_le (r + D) (show (e : ℤ) ≠ 0 by exact_mod_cast ep.ne')
  have hi := Int.lt_ediv_add_one_mul_self (r + D) (show (0 : ℤ) < e by exact_mod_cast ep)
  change t * e ≤ r + D at lo; change r + D < (t + 1) * e at hi
  have exp : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by rw [Nat.cast_sub ep, Nat.cast_one]
  have wit : w ∈ FractionalIdeal.spanSingleton B⁰ (Y ^ r) := by
    obtain ⟨b, h⟩ := mem t (-1) ((e : ℤ) - 1 - r) (by nlinarith)
    rw [FractionalIdeal.mem_spanSingleton]; refine ⟨b, ?_⟩; rw [Algebra.smul_def]
    rw [h, zpow_neg_one, mul_assoc _ (Y ^ _), ← zpow_add₀ nz, sub_add_cancel, ← exp,
      zpow_natCast]
    dsimp [w]; ring
  have wt : trace K L w = X ^ t := by
    change trace K L (algebraMap K L (X ^ t) * Y ^ (e - 1) / d) = _
    rw [mul_div_assoc, ← Algebra.smul_def, map_smul, one, smul_eq_mul, mul_one]
  refine ⟨Set.Subset.antisymm ?_ ?_, wit, wt⟩
  · rintro _ ⟨z, hz, rfl⟩; obtain ⟨b, hb⟩ := (FractionalIdeal.mem_spanSingleton ..).mp hz
    rw [Algebra.smul_def] at hb; change algebraMap B L b * Y ^ r = z at hb
    obtain ⟨c, hc⟩ := mem (-t) 1 r (by nlinarith); rw [zpow_one] at hc
    obtain ⟨a, ha⟩ := int (c * b); rw [map_mul, hc] at ha
    have zc :
      algebraMap K L (X ^ (-t)) * d * Y ^ r * algebraMap B L b / d = (X ^ (-t)) • z := by
      rw [← hb, Algebra.smul_def]; field_simp
    rw [zc, map_smul, smul_eq_mul] at ha
    apply (FractionalIdeal.mem_spanSingleton ..).mpr; refine ⟨a, ?_⟩
    rw [Algebra.smul_def]; rw [ha, zpow_neg]
    field_simp [zpow_ne_zero t (show X ≠ 0 from xn)]
  · intro z hz; obtain ⟨a, ha⟩ := (FractionalIdeal.mem_spanSingleton ..).mp hz
    refine
      ⟨(algebraMap A B a) • w,
        (FractionalIdeal.spanSingleton B⁰ (Y ^ r)).val.smul_mem _ wit, ?_⟩
    rw [Algebra.smul_def]
    rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A K L, ←
      Algebra.smul_def, map_smul, wt, smul_eq_mul]
    simpa only [Algebra.smul_def] using ha

private lemma dualTrace {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (P : PowerBasis K L)
    (i : Fin P.dim) :
    trace K L (P.gen ^ i.val / aeval P.gen (minpoly K P.gen).derivative) =
      if i.val = P.dim - 1 then 1 else 0 := by
  classical
  have pos : 0 < P.dim := P.finrank ▸ finrank_pos
  let k : Fin P.dim := ⟨P.dim - 1, by omega⟩
  have nd := natDegree_minpolyDiv_succ (Algebra.IsIntegral.isIntegral (R := K) P.gen)
  rw [P.natDegree_minpoly] at nd
  have c : (minpolyDiv K P.gen).coeff k.val = 1 := by
    change (minpolyDiv K P.gen).coeff (P.dim - 1) = _
    rw [show P.dim - 1 = (minpolyDiv K P.gen).natDegree by
    omega]
    exact (minpolyDiv_monic (Algebra.IsIntegral.isIntegral _)).coeff_natDegree
  have e := (Basis.traceDual_eq_iff (b := P.basis)).mp rfl k i
  rw [Basis.traceDual_powerBasis_eq, c, P.basis_eq_pow, traceForm_apply] at e
  simp only [div_eq_inv_mul, mul_one] at e ⊢; by_cases h : i = k
  · rw [ite_eq_left h] at e
    rwa [ite_eq_left (show i.val = P.dim - 1 from congrArg Fin.val h)]
  · rw [ite_eq_right h] at e; rwa [ite_eq_right (fun eq => h (Fin.ext eq))]

private lemma fieldData {A B K L : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field K] [Field L] [Algebra A B] [Algebra A K] [Algebra B L] [Algebra K L]
    [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L] [IsFractionRing A K]
    [IsFractionRing B L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Module.IsTorsionFree A B] (T : PowerBasis A B) (f : A[X]) (mf : f.Monic)
    (ir : Irreducible f) (ev : aeval T.gen f = 0) (df : T.dim = f.natDegree) :
    let t := T.gen
    let Y := algebraMap B L t
    let d := aeval t f.derivative
    differentIdeal A B = Ideal.span { d } ∧
      (∀ b : B,
          ∃ a : A, algebraMap A K a = trace K L (algebraMap B L b / algebraMap B L d)) ∧
        trace K L (Y ^ (f.natDegree - 1) / algebraMap B L d) = 1 := by
  classical
  intro t Y δ; let _traceLayerFree := Module.Free.of_basis T.basis
  let _traceLayerFinite := Module.Finite.of_basis T.basis
  let _traceLayerClosure : IsIntegralClosure B A L :=
    IsIntegralClosure.of_isIntegrallyClosed B A L
  have m : minpoly K Y = f.map (algebraMap A K) := by
    apply
      (minpoly.eq_of_irreducible_of_monic
          ((mf.irreducible_iff_irreducible_map_fraction_map (K := K)).mp ir) _
          (mf.map _)).symm
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, ev, map_zero]
  have dg : (minpoly K Y).natDegree = T.dim := by rw [m, mf.natDegree_map, df]
  have rk : finrank K L = T.dim := (IsFractionRing.finrank_eq A K B L).trans T.finrank
  have integ : IsIntegral K Y := Algebra.IsIntegral.isIntegral _
  have top : IntermediateField.adjoin K { Y } = ⊤ :=
    IntermediateField.eq_of_le_of_finrank_le le_top
      (by
        rw [IntermediateField.adjoin.finrank integ, dg, ← rk]
        exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq.le)
  have gen : Algebra.adjoin K { Y } = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, top]; rfl
  let P := PowerBasis.ofAdjoinEqTop integ gen
  have py : P.gen = Y := PowerBasis.ofAdjoinEqTop_gen ..
  have dim : P.dim = T.dim := P.finrank.symm.trans rk
  have ma : minpoly A t = f := by
    apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
    have mi :=
      minpoly.isIntegrallyClosed_eq_field_fractions' K
        (IsIntegralClosure.isIntegral A L t |>.map (IsScalarTower.toAlgHom A B L))
    change minpoly K Y = (minpoly A Y).map _ at mi
    have mt : minpoly A Y = minpoly A t :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom A B L) (IsFractionRing.injective B L) t
    rw [mt] at mi; exact mi.symm.trans m
  have dd : aeval P.gen (minpoly K P.gen).derivative = algebraMap B L δ := by
    rw [py, m, derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply]
  have tr (i : Fin T.dim) :
    trace K L (algebraMap B L (T.basis i) / algebraMap B L δ) =
      if i.val = T.dim - 1 then 1 else 0 := by
    have z := dualTrace P ((finCongr dim.symm) i); rw [dd, py] at z
    change
      trace K L (Y ^ i.val / algebraMap B L δ) =
        (if i.val = P.dim - 1 then 1 else 0) at z
    rw [dim] at z; rw [T.basis_eq_pow, map_pow]; exact z
  refine ⟨?_, ?_, ?_⟩
  · have eq := conductor_mul_differentIdeal A K L t gen
    rw [conductor_eq_top_of_adjoin_eq_top T.adjoin_gen_eq_top, Ideal.top_mul, ma] at eq
    exact eq
  · intro b
    refine ⟨∑ i : Fin T.dim, if i.val = T.dim - 1 then T.basis.repr b i else 0, ?_⟩
    have expand :
      algebraMap B L b / algebraMap B L δ =
        ∑ i : Fin T.dim,
          algebraMap A K (T.basis.repr b i) •
            (algebraMap B L (T.basis i) / algebraMap B L δ) := by
      conv_lhs => rw [← T.basis.sum_repr b, map_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B L,
        IsScalarTower.algebraMap_apply A K L, Algebra.smul_def, mul_div_assoc]
    rw [expand, map_sum, map_sum]; apply Finset.sum_congr rfl; intro i _
    rw [map_smul, tr, smul_eq_mul]; split_ifs <;> simp
  · let i : Fin T.dim := ⟨T.dim - 1, by have z := T.dim_pos; omega⟩; have h := tr i
    rw [ite_eq_left (show i.val = T.dim - 1 from rfl), T.basis_eq_pow, map_pow] at h
    exact df ▸ h

private lemma layerData {A B : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] (π x : A) (q s h : ℕ) (hq : 2 ≤ q) (ux : Irreducible x)
    (pr : (stage π q s).eval x ^ (q - 1) = -π) (div : π ∣ (q : A)) (y : B)
    (uy : Irreducible y) (eq : aeval y (stage π q h) = algebraMap A B x) :
    let e := q ^ h
    let D := h * ((q - 1) * q ^ (s + h))
    Associated (algebraMap A B x) (y ^ e) ∧
      Associated (aeval y (stage π q h - C x).derivative) (y ^ D) := by
  intro e D; let d := (q - 1) * q ^ s
  have dp : 0 < d := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  let b := algebraMap A B π; let a := algebraMap A B x
  have lower := firstAssoc π x q s hq ux pr
  have dv : x ∣ π := (lower.dvd_iff_dvd_right).mpr (dvd_pow_self _ dp.ne')
  obtain ⟨c, hc⟩ := dv
  have er := errorTerm b y q h hq; obtain ⟨l, hl⟩ := er
  rw [← elementError π y q h, eq] at hl; change a - y ^ e = b * y * l at hl
  have bc : b = a * algebraMap A B c := by
    rw [show b = algebraMap A B π from rfl, hc, map_mul]
  let v := 1 + y * (-(algebraMap A B c * l))
  have uv : IsUnit v := nearOne _ _ uy.not_isUnit
  have rel : Associated a (y ^ e) :=
    ⟨uv.unit, by change a * v = y ^ e; rw [bc] at hl; dsimp [v]; linear_combination hl⟩
  have ab : Associated b (a ^ d) := by
    have key := lower.map (algebraMap A B)
    rw [map_pow] at key; exact key
  have ad := ((ab.trans rel.pow_pow).pow_pow (n := h))
  have ex : e * (d * h) = D := by dsimp [e, d, D]; rw [pow_add]; ring
  rw [← pow_mul, ← pow_mul, ex] at ad; refine ⟨rel, ?_⟩
  rw [derivative_sub, derivative_C, sub_zero]
  exact (derivAssoc π q h hq div y uy.not_isUnit).trans ad

/-- **Exact relative trace ideals in the sparse Lubin–Tate tower.**
Start in layer m≥1 with its primitive uniformizer, for the Lubin–Tate polynomial
πT+Tᑫ. To reach layer n>m, adjoin a preimage of the uniformizer under n−m iterations.
Put e=q^(n−m) and D=(n−m)(q−1)q^(n−1). The relative different has exponent D. For
every integer r, even negative, the trace of the r-th power of the upper maximal ideal
is the t-th power downstairs, where t is the floor of (r+D)/e. If P is the relative
Eisenstein polynomial and y its root, the lower uniformizer to the power t times
y^(e−1)/P′(y) belongs to the source ideal and its trace is the lower uniformizer to
the power t. For q=3, m=1 and n=3, the trace exponent is four at r=8 and five at r=9.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter I, Examples 4.2 and 4.7, pp. 46–47; sparse tower construction, pp. 37–39.
The examples compute the ramification filtration. The relative fractional trace ideals
and the elements attaining their exponents are derived here. -/
public theorem lubin_tate_relative_fractional_trace_ideals {A : Type*} [CommRing A]
    [IsDomain A] [IsDiscreteValuationRing A] (π x : A) (q s h : ℕ) (hq : 2 ≤ q)
    (hh : 0 < h) (ux : Irreducible x) (np : π ∈ maximalIdeal A) (div : π ∣ (q : A))
    (F : ℕ → A[X]) (start : F 0 = X) (step : ∀ j, F (j + 1) = C π * F j + (F j) ^ q)
    (prim : (F s).eval x ^ (q - 1) = -π) :
    let P := F h - C x
    let B := AdjoinRoot P
    let y := AdjoinRoot.root P
    let e := q ^ h
    let D := h * ((q - 1) * q ^ (s + h))
    let δ := aeval y P.derivative
    P.Monic ∧
      P.IsEisensteinAt (maximalIdeal A) ∧
        P.natDegree = e ∧
          ∃ _relativeTraceDomain : IsDomain B,
            ∃ _relativeTraceDVR : IsDiscreteValuationRing B,
              ∃ _relativeTraceTorsionFree : Module.IsTorsionFree A B,
                Irreducible y ∧
                  ∀ (K L : Type*) [Field K] [Field L] [Algebra A K] [Algebra B L]
                    [Algebra K L] [Algebra A L] [IsScalarTower A B L]
                    [IsScalarTower A K L] [IsFractionRing A K] [IsFractionRing B L]
                    [FiniteDimensional K L] [Algebra.IsSeparable K L],
                    differentIdeal A B = (maximalIdeal B) ^ D ∧
                      finrank K L = e ∧
                        (∀ r : ℤ,
                            let t := (r + (D : ℤ)) / (e : ℤ)
                            let X₀ := algebraMap A K x
                            let Y₀ := algebraMap B L y
                            let w :=
                              algebraMap K L (X₀ ^ t) * Y₀ ^ (e - 1) / algebraMap B L δ
                            trace K L ''
                                  (FractionalIdeal.spanSingleton B⁰ (Y₀ ^ r) : Set L) =
                                (FractionalIdeal.spanSingleton A⁰ (X₀ ^ t) : Set K) ∧
                              w ∈ FractionalIdeal.spanSingleton B⁰ (Y₀ ^ r) ∧
                                trace K L w = X₀ ^ t) ∧
                          (q = 3 →
                            s = 0 →
                              h = 2 →
                                D = 36 ∧
                                  (8 + (D : ℤ)) / (e : ℤ) = 4 ∧
                                    (9 + (D : ℤ)) / (e : ℤ) = 5) := by
  have same : F = stage π q := by
    funext j
    induction j with
    | zero => exact start
    | succ j ih => rw [step, ih]; rfl
  subst F; intro P B y e D δ; obtain ⟨mf, deg, ei⟩ := eisen π x q h hq np ux
  have ep : 0 < e := pow_pos (by omega) _; have pp : 0 < P.natDegree := deg ▸ ep
  have ir : Irreducible P :=
    ei.irreducible (maximalIdeal.isMaximal A).isPrime mf.isPrimitive pp
  let _relativeTraceDomain : IsDomain B := AdjoinRoot.isDomain_of_prime ir.prime
  let _relativeTraceDVR : IsDiscreteValuationRing B :=
    AdjoinRoot.isDiscreteValuationRing_of_isEisensteinAt P ei mf pp
  let _relativeTraceFree : Module.Free A B := mf.free_adjoinRoot
  have iy : Irreducible y := AdjoinRoot.irreducible_root_of_isEisensteinAt P ei mf pp
  refine ⟨mf, ei, deg, _relativeTraceDomain, _relativeTraceDVR, inferInstance, iy, ?_⟩
  intro K L _ _ _ _ _ _ _ _ _ _ _ _; let T := AdjoinRoot.powerBasis' mf
  have ev : aeval y P = 0 := (AdjoinRoot.aeval_eq P).trans AdjoinRoot.mk_self
  have rel : aeval y (stage π q h) = algebraMap A B x := by
    change aeval y (stage π q h - C x) = 0 at ev
    rwa [map_sub, aeval_C, sub_eq_zero] at ev
  obtain ⟨a, d⟩ := layerData π x q s h hq ux prim div y iy rel
  change Associated δ (y ^ D) at d
  obtain ⟨di, tint, one⟩ :=
    fieldData (K := K) (L := L) T P mf ir ev (AdjoinRoot.powerBasis'_dim mf)
  change differentIdeal A B = Ideal.span { δ } at di
  have dn : δ ≠ 0 := by
    intro z; obtain ⟨u, hu⟩ := d; rw [z, zero_mul] at hu
    exact pow_ne_zero _ iy.ne_zero hu.symm
  refine
    ⟨di.trans ?_,
      (IsFractionRing.finrank_eq A K B L).trans
        (T.finrank.trans ((AdjoinRoot.powerBasis'_dim mf).trans deg)),
      ?_, ?_⟩
  · rw [iy.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr d
  · intro r
    apply
      ranges x y δ e D ep
        (fun z => ux.ne_zero ((IsFractionRing.injective A K) (z.trans (map_zero _).symm)))
        iy.ne_zero dn a d tint _ r
    change
      trace K L ((algebraMap B L y) ^ (P.natDegree - 1) / algebraMap B L δ) = 1 at one
    change P.natDegree = e at deg; rwa [deg] at one
  · rintro rfl rfl rfl; decide


end IsDiscreteValuationRing
