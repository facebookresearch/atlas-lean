/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.HilbertSymbol.ProductFormula
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.NormCriterion
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# Local fibers and the quaternion obstruction for Iskovskikh's conic bundle
-/

namespace HilbertSymbol
private abbrev left {R : Type*} [CommRing R] (x w : R) :=
  3 * w ^ 2 - x ^ 2

private abbrev right {R : Type*} [CommRing R] (x w : R) :=
  x ^ 2 - 2 * w ^ 2

private abbrev normed {F : Type*} [Field F] (a : F) :=
  ∃ y z : F, y ^ 2 + z ^ 2 = a

private noncomputable def symb {F : Type*} [Field F] (a : F) : ℤ := by
  classical exact if h : a = 0 then 0 else hilbertSymbol F (Units.mk0 a h) (-1)

private noncomputable def chart {F : Type*} [Field F] (x w : F) : F := by
  classical exact if left x w = 0 then right x w else left x w

private lemma unitSymbol {F : Type*} [Field F] (u : Fˣ) :
    symb (u : F) = hilbertSymbol F u (-1) := by
  simp only [symb, dite_eq_right u.ne_zero]
  congr 1; exact Units.ext rfl

private lemma ofNorm {F : Type*} [Field F] [CharZero F] {a : F} (ne : a ≠ 0) :
    symb a = 1 ↔ normed a := by
  rw [symb, dite_eq_right ne,
    hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq (by norm_num : (2 : F) ≠ 0)]
  simp only [Units.val_mk0, Units.val_neg, Units.val_one, neg_one_mul, sub_neg_eq_add]
  exact exists_congr (fun _ => exists_congr fun _ => eq_comm)

private lemma symMul {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (an : a ≠ 0) (bn : b ≠ 0) :
    symb (a * b) = symb a * symb b := by
  let u := Units.mk0 a an; let v := Units.mk0 b bn
  change symb ((u * v : ℚ_[p]ˣ) : ℚ_[p]) = symb (u : ℚ_[p]) * symb (v : ℚ_[p])
  rw [unitSymbol, unitSymbol, unitSymbol]; exact padicHilbertSymbol.mul_left u v (-1)

private lemma agree {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (an : a ≠ 0) (bn : b ≠ 0)
    (sol : normed (a * b)) : symb a = symb b := by
  have eq := (ofNorm (mul_ne_zero an bn)).mpr sol; rw [symMul an bn] at eq
  have av := hilbertSymbol.eq_one_or_neg_one (F := ℚ_[p]) (Units.mk0 a an) (-1)
  have bv := hilbertSymbol.eq_one_or_neg_one (F := ℚ_[p]) (Units.mk0 b bn) (-1)
  simp only [symb, dite_eq_right an, dite_eq_right bn] at eq ⊢
  rcases av with ha | ha <;> rcases bv with hb | hb <;> rw [ha, hb] at eq ⊢ <;>
    norm_num at *

private lemma oddUnit {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {u : ℤ_[p]} (unit : IsUnit u) :
    symb (u : ℚ_[p]) = 1 := by
  obtain ⟨v, rfl⟩ := unit
  exact (unitSymbol (unitZpToQp v)).trans (hilbert_symbol_units_eq_one_of_odd p hp v (-1))

private lemma modUnit {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) :
    IsUnit a ↔ PadicInt.toZMod a ≠ 0 := by
  change _ ↔ a ∉ RingHom.ker PadicInt.toZMod
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not.symm

private lemma notUnitDvd {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) :
    ¬IsUnit a ↔ (p : ℤ_[p]) ∣ a := by
  rw [modUnit, not_not, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

private lemma oneUnit {p : ℕ} [Fact p.Prime] (x w : ℤ_[p])
    (primitive : IsUnit x ∨ IsUnit w) : IsUnit (left x w) ∨ IsUnit (right x w) := by
  simp only [modUnit] at *; let π : ℤ_[p] →+* ZMod p := PadicInt.toZMod; by_contra! h
  have a : left (π x) (π w) = 0 := by
    simpa only [left, map_sub, map_mul, map_ofNat, map_pow] using h.1
  have b : right (π x) (π w) = 0 := by
    simpa only [right, map_sub, map_mul, map_ofNat, map_pow] using h.2
  have sq : (π w) ^ 2 = 0 := by dsimp [left, right] at a b; linear_combination a + b
  have wz : π w = 0 := by simpa using sq
  rw [show π w = 0 from wz] at b; have xz : π x = 0 := by simpa [right] using b
  exact primitive.elim (fun h => h xz) (fun h => h wz)

private lemma oddEval {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (x w : ℤ_[p])
    (pr : IsUnit x ∨ IsUnit w) (sol : normed (left (x : ℚ_[p]) w * right x w)) :
    symb (chart (x : ℚ_[p]) w) = 1 := by
  classical
  let a := left x w; let b := right x w; change normed ((a : ℚ_[p]) * (b : ℚ_[p])) at sol
  change symb (if (a : ℚ_[p]) = 0 then (b : ℚ_[p]) else (a : ℚ_[p])) = 1
  rcases oneUnit x w pr with ua | ub
  · have an : (a : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr ua.ne_zero
    rw [ite_eq_right an]; exact oddUnit hp ua
  · by_cases an : (a : ℚ_[p]) = 0
    · rw [ite_eq_left an]; exact oddUnit hp ub
    · rw [ite_eq_right an, agree an (PadicInt.coe_ne_zero.mpr ub.ne_zero) sol]
      exact oddUnit hp ub

private abbrev Z2 :=
  ℤ_[2]

private abbrev Q2 :=
  ℚ_[2]

private noncomputable abbrev red : Z2 →+* ZMod 8 :=
  PadicInt.toZModPow 3

private def sign8 (u : ZMod 8) : ℤ :=
  if u = 1 ∨ u = 2 ∨ u = 5 then 1 else -1

private lemma oddRed (u : Z2ˣ) : ¬(2 : ZMod 8) ∣ red u.val := by
  have h := IsUnit.map red u.isUnit
  exact fun d => (by decide +kernel : ¬IsUnit (2 : ZMod 8)) (isUnit_of_dvd_unit d h)

private lemma unitChar (e : ℕ) (u : Z2ˣ) :
    symb ((2 : Q2) ^ e * (u.val : Q2)) = if (red u.val).val % 4 = 1 then 1 else -1 := by
  let g :=
    Units.mk0 ((2 : Q2) ^ e * (u.val : Q2))
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (PadicInt.coe_ne_zero.mpr u.ne_zero))
  have h :=
    padicHilbertSymbol.eq_formula_two g (-1) (e : ℤ) 0 u (-1) (by simp [g]) (by simp)
  change hilbertSymbol Q2 g (-1) = _ at h; rw [← unitSymbol g] at h
  change symb ((2 : Q2) ^ e * (u.val : Q2)) = _ at h
  simp only [Units.val_neg, Units.val_one, map_neg, map_one, Int.natAbs_natCast,
    Int.natAbs_zero, zero_mul, add_zero] at h
  rw [h]; change (-1 : ℤ) ^ (((red u.val).val - 1) / 2 * 3 + e * 6) = _
  rw [pow_add, show (-1 : ℤ) ^ (e * 6) = 1 from by rw [mul_comm, pow_mul]; norm_num,
    mul_one]
  exact
    (by decide +kernel :
        ∀ t : ZMod 8,
          (∀ a : ZMod 8, t ≠ 2 * a) →
            (-1 : ℤ) ^ ((t.val - 1) / 2 * 3) = (if t.val % 4 = 1 then 1 else -1))
      _ (fun a h => oddRed u ⟨a, h⟩)

private lemma dyadicChar {t : Z2} (h : red t ≠ 0 ∧ red t ≠ 4) :
    (t : Q2) ≠ 0 ∧ symb (t : Q2) = sign8 (red t) := by
  have tn : t ≠ 0 := fun e => h.1 (by rw [e, map_zero])
  refine ⟨PadicInt.coe_ne_zero.mpr tn, ?_⟩; by_cases u : IsUnit t
  · obtain ⟨v, rfl⟩ := u; have s := unitChar 0 v; simp only [pow_zero, one_mul] at s
    rw [s]
    exact
      (by decide +kernel :
          ∀ r : ZMod 8,
            (∀ a : ZMod 8, r ≠ 2 * a) → (if r.val % 4 = 1 then (1 : ℤ) else -1) = sign8 r)
        _ (fun a h => oddRed v ⟨a, h⟩)
  · obtain ⟨c, hc⟩ := (notUnitDvd t).mp u
    have cu : IsUnit c := by
      by_contra bad; obtain ⟨b, hb⟩ := (notUnitDvd c).mp bad
      rw [hc, hb, map_mul, map_mul, map_natCast] at h
      exact (by decide +kernel : ∀ z : ZMod 8, ¬(2 * (2 * z) ≠ 0 ∧ 2 * (2 * z) ≠ 4)) _ h
    obtain ⟨v, rv⟩ := cu; subst c; have s := unitChar 1 v; rw [hc, map_mul, map_natCast]
    change symb ((2 : Q2) * (v.val : Q2)) = _; rw [pow_one] at s; rw [s]
    exact
      (by decide +kernel :
          ∀ r : ZMod 8,
            (∀ a : ZMod 8, r ≠ 2 * a) →
              (if r.val % 4 = 1 then (1 : ℤ) else -1) = sign8 (2 * r))
        _ (fun a h => oddRed v ⟨a, h⟩)

private lemma redZero (x : Z2) : red x = 0 ↔ (8 : Z2) ∣ x := by
  change x ∈ RingHom.ker (PadicInt.toZModPow 3) ↔ _
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; norm_num

private lemma fourDvd (x : Z2) : (4 : Z2) ∣ x ↔ red x = 0 ∨ red x = 4 := by
  constructor
  · rintro ⟨w, rfl⟩; rw [map_mul, map_ofNat]
    exact (by decide +kernel : ∀ a : ZMod 8, 4 * a = 0 ∨ 4 * a = 4) _
  · rintro (h | h)
    · exact dvd_trans (show (4 : Z2) ∣ 8 from ⟨2, by norm_num⟩) ((redZero _).mp h)
    · obtain ⟨v, eq⟩ := (redZero (x - 4)).mp (by rw [map_sub, map_ofNat, h, sub_self])
      exact ⟨2 * v + 1, by linear_combination eq⟩

private abbrev odd8 (x : ZMod 8) :=
  ∀ a : ZMod 8, x ≠ 2 * a

private lemma goodRed {x : Z2} (h : IsUnit x) : odd8 (red x) := by
  obtain ⟨u, rfl⟩ := h
  exact fun a e => oddRed u ⟨a, e⟩

private lemma table :
    ∀ x w : ZMod 8,
      odd8 x ∨ odd8 w →
        let a := left x w
        let b := right x w
        (a ≠ 0 ∧ a ≠ 4) ∧
          (b ≠ 0 ∧ b ≠ 4) ∧
            (sign8 a * sign8 b = 1 ↔ x = 0 ∨ x = 4) ∧
              (sign8 a * sign8 b = 1 → sign8 a = -1) :=
  by decide +kernel

private lemma dyadic (x w : Z2) (pr : IsUnit x ∨ IsUnit w) :
    let a := left (x : Q2) w
    let b := right (x : Q2) w
    (normed (a * b) ↔ (4 : Z2) ∣ x) ∧ (normed (a * b) → symb (chart (x : Q2) w) = -1) := by
  classical
  intro a b; obtain ⟨fl, fr, ok, sg⟩ := table (red x) (red w) (pr.imp goodRed goodRed)
  have l : red (left x w) = left (red x) (red w) := by simp [left, map_ofNat]
  have r : red (right x w) = right (red x) (red w) := by simp [right, map_ofNat]
  obtain ⟨an, v⟩ := dyadicChar (l.symm ▸ fl); obtain ⟨bn, t⟩ := dyadicChar (r.symm ▸ fr)
  change a ≠ 0 at an; change b ≠ 0 at bn; change symb a = _ at v; change symb b = _ at t
  rw [l] at v; rw [r] at t; have eq := ofNorm (mul_ne_zero an bn)
  rw [symMul an bn, v, t] at eq; refine ⟨eq.symm.trans (ok.trans (fourDvd x).symm), ?_⟩
  intro sol; change symb (if _ then _ else a) = _; rw [ite_eq_right an, v]
  exact sg (eq.mpr sol)

private lemma dilate {F : Type*} [Field F] (x w c : F) (ne : c ≠ 0) :
    chart (c * x) (c * w) = chart x w * c ^ 2 := by
  classical
  have a : left (c * x) (c * w) = left x w * c ^ 2 := by dsimp [left]; ring
  have b : right (c * x) (c * w) = right x w * c ^ 2 := by dsimp [right]; ring
  simp only [chart, a, b, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), ne, or_false]
  split_ifs <;> rfl

private lemma scaleSymbol {F : Type*} [Field F] (v c : F) (cn : c ≠ 0) :
    symb (v * c ^ 2) = symb v := by
  by_cases zero : v = 0
  · simp [zero]
  · let u := Units.mk0 v zero; let k := Units.mk0 c cn
    change symb ((u * k ^ 2 : Fˣ) : F) = symb (u : F); rw [unitSymbol, unitSymbol]
    exact hilbertSymbol.mul_sq_left u (-1) k

private lemma scaleSol {F : Type*} [Field F] (x w c : F) (cn : c ≠ 0) :
    normed (left (c * x) (c * w) * right (c * x) (c * w)) ↔
      normed (left x w * right x w) := by
  constructor
  · rintro ⟨u, v, e⟩; refine ⟨u / c ^ 2, v / c ^ 2, ?_⟩; field_simp
    dsimp [left, right] at e ⊢; linear_combination e
  · rintro ⟨u, v, e⟩; refine ⟨c ^ 2 * u, c ^ 2 * v, ?_⟩; dsimp [left, right] at e ⊢
    linear_combination c ^ 4 * e

private lemma normalize {p : ℕ} [Fact p.Prime] {x w : ℚ_[p]} (nz : x ≠ 0 ∨ w ≠ 0) :
    ∃ c : ℚ_[p],
      c ≠ 0 ∧
        ∃ a b : ℤ_[p],
          (a : ℚ_[p]) = c * x ∧ (b : ℚ_[p]) = c * w ∧ (IsUnit a ∨ IsUnit b) := by
  by_cases h : ‖x‖ ≤ ‖w‖
  · have n : w ≠ 0 := by
      rintro rfl; have zero : x = 0 := by simpa using h
      exact nz.elim (fun n => n zero) (fun n => n rfl)
    have s : ‖w⁻¹ * x‖ ≤ 1 := by
      rw [norm_mul, norm_inv, inv_mul_eq_div]
      exact (div_le_one (norm_pos_iff.mpr n)).mpr h
    exact
      ⟨w⁻¹, inv_ne_zero n, ⟨_, s⟩, 1, rfl, (inv_mul_cancel₀ n).symm, Or.inr isUnit_one⟩
  · have n : x ≠ 0 := by rintro rfl; simp at h
    have s : ‖x⁻¹ * w‖ ≤ 1 := by
      rw [norm_mul, norm_inv, inv_mul_eq_div]
      exact (div_le_one (norm_pos_iff.mpr n)).mpr (le_of_not_ge h)
    exact
      ⟨x⁻¹, inv_ne_zero n, 1, ⟨_, s⟩, (inv_mul_cancel₀ n).symm, rfl, Or.inl isUnit_one⟩

private lemma localEval (p : ℕ) [Fact p.Prime] (x w : ℚ_[p]) (nz : x ≠ 0 ∨ w ≠ 0)
    (sol : normed (left x w * right x w)) : symb (chart x w) = if p = 2 then -1 else 1 := by
  obtain ⟨c, cn, a, b, ha, hb, pr⟩ := normalize nz; have h := (scaleSol x w c cn).mpr sol
  have e := dilate x w c cn; rw [← ha, ← hb] at h e
  rw [← scaleSymbol (chart x w) c cn, ← e]; split_ifs with hp
  · subst p; exact (dyadic a b pr).2 h
  · exact oddEval hp a b pr h

private lemma imageTwo (x : Q2) :
    normed (left x 1 * right x 1) ↔ ∃ t : Z2, x = 4 * (t : Q2) := by
  constructor
  · intro sol
    obtain ⟨c, cn, a, b, ha, hb, pr⟩ :=
      normalize (x := x) (w := (1 : Q2)) (Or.inr one_ne_zero)
    rw [mul_one] at hb; have h := (scaleSol x 1 c cn).mpr sol
    rw [mul_one, ← ha, ← hb] at h; obtain ⟨t, ht⟩ := (dyadic a b pr).1.mp h
    have bu : IsUnit b :=
      pr.resolve_left
        (fun u =>
          ((notUnitDvd (2 : Z2)).mpr (by exact dvd_refl _))
            (isUnit_of_dvd_unit (show (2 : Z2) ∣ a from ⟨2 * t, by rw [ht]; ring⟩) u))
    obtain ⟨v, rfl⟩ := bu; refine ⟨t * (v⁻¹ : Z2ˣ).val, ?_⟩; apply mul_left_cancel₀ cn
    rw [← ha, ht, ← hb]; push_cast; have e := congrArg (fun s : Z2 => (s : Q2)) v.mul_inv
    push_cast at e
    change (4 : Q2) * (t : Q2) = (v.val : Q2) * (4 * ((t : Q2) * ((v⁻¹).val : Q2)))
    linear_combination -(4 * (t : Q2)) * e
  · rintro ⟨t, rfl⟩; exact (dyadic (4 * t) 1 (Or.inr isUnit_one)).1.mpr (dvd_mul_right ..)

private lemma arch {x w : ℝ} (nz : x ≠ 0 ∨ w ≠ 0) (sol : normed (left x w * right x w)) :
    0 < chart x w := by
  classical
  obtain ⟨y, z, e⟩ := sol
  have prod : 0 ≤ left x w * right x w := by nlinarith [sq_nonneg y, sq_nonneg z]
  have wn : w ≠ 0 := by
    rintro rfl; have xn := nz.resolve_right (not_not.mpr rfl)
    dsimp [left, right] at prod; nlinarith [sq_pos_of_ne_zero (pow_ne_zero 2 xn)]
  have sum : 0 < left x w + right x w := by
    dsimp [left, right]
    nlinarith [sq_pos_of_ne_zero wn]
  rcases mul_nonneg_iff.mp prod with h | h
  · unfold chart; split_ifs with hl
    · linarith
    · exact lt_of_le_of_ne h.1 (Ne.symm hl)
  · linarith [h.1, h.2]

private lemma mapChart {F K : Type*} [Field F] [Field K] (m : F →+* K) (x w : F) :
    m (chart x w) = chart (m x) (m w) := by
  classical
  have a : m (left x w) = left (m x) (m w) := by simp [left, map_ofNat]
  have b : m (right x w) = right (m x) (m w) := by simp [right, map_ofNat]
  dsimp only [chart]; rw [← a, ← b]; by_cases h : left x w = 0
  · rw [h, map_zero, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right (fun z => h (m.injective (z.trans m.map_zero.symm)))]

private lemma mapSol {F K : Type*} [Field F] [Field K] (m : F →+* K) {x w : F}
    (h : normed (left x w * right x w)) : normed (left (m x) (m w) * right (m x) (m w)) := by
  obtain ⟨u, v, h⟩ := h
  exact
    ⟨m u, m v, by
      simpa only [left, right, map_mul, map_sub, map_pow, map_ofNat, map_add] using
        congrArg m h⟩

private lemma finitePoint (p : ℕ) [hp : Fact p.Prime] :
    ∃ x : ℚ_[p], normed (left x 1 * right x 1) := by
  by_cases two : p = 2
  · subst p; exact ⟨0, (imageTwo 0).mpr ⟨0, by simp⟩⟩
  have witness (a : ℤ_[p]) (good : IsUnit (left a 1 * right a 1)) :
    normed (left (a : ℚ_[p]) 1 * right (a : ℚ_[p]) 1) :=
    (ofNorm (a := ((left a 1 * right a 1 : ℤ_[p]) : ℚ_[p]))
          (PadicInt.coe_ne_zero.mpr good.ne_zero)).mp
      (oddUnit two good)
  by_cases three : p = 3
  · subst p; refine ⟨_, witness 1 ?_⟩; rw [modUnit]; norm_num [left, right, map_ofNat]
    exact (ZMod.natCast_eq_zero_iff (2 : ℕ) 3).not.mpr (by decide)
  · refine ⟨_, witness 0 ?_⟩; rw [modUnit]
    have n : ¬p ∣ 6 := fun h =>
      ((hp.out.dvd_mul.mp (show p ∣ 2 * 3 from h)).imp
            (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
            (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp).elim
        two three
    have ne : ((6 : ℕ) : ZMod p) ≠ 0 := fun e => n ((ZMod.natCast_eq_zero_iff ..).mp e)
    convert (neg_ne_zero.mpr ne) using 1; norm_num [left, right, map_ofNat]

private lemma realPoint : ∃ x : ℝ, normed (left x 1 * right x 1) :=
  ⟨3 / 2, Real.sqrt (3 / 16), 0, by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num [left, right]⟩

private noncomputable def localRat (a : ℚˣ) (p : Nat.Primes) : ℤ := by
  letI _conicPrime : Fact p.val.Prime := ⟨p.prop⟩
  exact
    padicHilbertSymbol p.val (Units.map (Rat.castHom ℚ_[p.val]).toMonoidHom a)
      (Units.map (Rat.castHom ℚ_[p.val]).toMonoidHom (-1 : ℚˣ))

private lemma mapValue {F : Type*} [Field F] [CharZero F] (a : ℚˣ) :
    hilbertSymbol F (Units.map (Rat.castHom F).toMonoidHom a)
        (Units.map (Rat.castHom F).toMonoidHom (-1 : ℚˣ)) =
      symb ((a : ℚ) : F) := by
  let m := Rat.castHom F
  have h : Units.map m.toMonoidHom (-1 : ℚˣ) = (-1 : Fˣ) :=
    Units.ext (by change m (-1) = -1; rw [map_neg, map_one])
  rw [show Units.map (Rat.castHom F).toMonoidHom (-1 : ℚˣ) = (-1 : Fˣ) from h]
  exact (unitSymbol (Units.map m.toMonoidHom a)).symm

private lemma impossible (x w : ℚ) (nz : x ≠ 0 ∨ w ≠ 0) :
    ¬normed (left x w * right x w) := by
  classical
  intro sol
  have pos :=
    arch (x := ((x : ℚ) : ℝ)) (w := ((w : ℚ) : ℝ)) (by exact_mod_cast nz)
      (mapSol (Rat.castHom ℝ) sol)
  change 0 < chart (Rat.castHom ℝ x) (Rat.castHom ℝ w) at pos; rw [← mapChart] at pos
  have cn : chart x w ≠ 0 := fun eq =>
    (by rw [eq, map_zero] at pos; exact lt_irrefl _ pos)
  let a := Units.mk0 (chart x w) cn
  have ev (p : Nat.Primes) : localRat a p = if p.val = 2 then -1 else 1 := by
    let _conicPrimeEval : Fact p.val.Prime := ⟨p.prop⟩
    change hilbertSymbol ℚ_[p.val] _ _ = _; rw [mapValue]
    change symb ((Rat.castHom ℚ_[p.val]) (chart x w)) = _; rw [mapChart]
    exact
      localEval p.val _ _
        (nz.imp
          (fun h z => h ((Rat.castHom ℚ_[p.val]).injective (z.trans (map_zero _).symm)))
          (fun h z => h ((Rat.castHom ℚ_[p.val]).injective (z.trans (map_zero _).symm))))
        (mapSol _ sol)
  have inf :
    realHilbertSymbol (Units.map (Rat.castHom ℝ).toMonoidHom a)
        (Units.map (Rat.castHom ℝ).toMonoidHom (-1 : ℚˣ)) =
      1 := by
    change hilbertSymbol ℝ _ _ = _; rw [mapValue]; apply (ofNorm (ne_of_gt pos)).mpr
    exact ⟨Real.sqrt _, 0, by rw [Real.sq_sqrt pos.le]; ring⟩
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  have only : ∏ᶠ p, localRat a p = -1 := by
    rw [finprod_eq_single _ two
        (fun p h => by rw [ev, ite_eq_right (fun e => h (Subtype.ext e))]),
      ev]
    decide
  have prodFormula := (Rat.hilbertSymbol_product_formula a (-1)).2
  change realHilbertSymbol _ _ * (∏ᶠ p, localRat a p) = 1 at prodFormula
  rw [inf, only] at prodFormula; norm_num at prodFormula

/-- **The dyadic image and Brauer sum of Iskovskikh’s conic bundle.** The fiber over
$[x:w]$ is given by the sum of two squares equal to $(3w^2-x^2)(x^2-2w^2)$ in the
chart with nonzero homogenizing coordinate. This norm test also decides whether the
projective conic has a point: a point at infinity alone would make $-1$ a square,
in which case every element is a sum of two squares. Use the geometric identification
of the extended quaternion class with $(3w^2-x^2,-1)$, using $(x^2-2w^2,-1)$ when
the first factor vanishes. A positive Hilbert sign denotes invariant zero and a
negative sign denotes invariant one half.

The image on the dyadic affine line is exactly $4\mathbb Z_2$; infinity is absent.
Every odd prime and the real place admit a point. On every local point the sign is
negative at two and positive elsewhere, so the Brauer sum is one half. Reciprocity
excludes a rational point. The arithmetic assertions use the local Hilbert symbol
formulas and product formula, not a hypothesis that a fiber or a Brauer set is empty.

Source: Bjorn Poonen, [*Rational Points on Varieties*](https://math.mit.edu/~poonen/papers/Qpoints.pdf),
§8.2.5, Propositions 8.2.14–15, pp. 232–235. The exact dyadic image is a deduction. -/
public theorem iskovskikh_conic_bundle_dyadic_image_and_brauer_sum :
    let A {R : Type} [CommRing R] (x w : R) := 3 * w ^ 2 - x ^ 2
    let B {R : Type} [CommRing R] (x w : R) := x ^ 2 - 2 * w ^ 2
    let point {K : Type} [Field K] (x w : K) := ∃ y z : K, y ^ 2 + z ^ 2 = A x w * B x w
    let val {K : Type} [Field K] (x w : K) : ℤ := by
      classical
        exact
        let t := if A x w = 0 then B x w else A x w
        if h : t = 0 then 0 else hilbertSymbol K (Units.mk0 t h) (-1)
    (∀ x : ℚ_[2], point x 1 ↔ ∃ a : ℤ_[2], x = 4 * (a : ℚ_[2])) ∧
      ¬point (1 : ℚ_[2]) 0 ∧
        (∀ p : ℕ, [Fact p.Prime] → ∃ x : ℚ_[p], point x 1) ∧
          (∃ x : ℝ, point x 1) ∧
            (∀ p : ℕ,
                [Fact p.Prime] →
                  ∀ x w : ℚ_[p],
                    (x ≠ 0 ∨ w ≠ 0) → point x w → val x w = if p = 2 then -1 else 1) ∧
              (∀ x w : ℝ, (x ≠ 0 ∨ w ≠ 0) → point x w → val x w = 1) ∧
                ∀ x w : ℚ, (x ≠ 0 ∨ w ≠ 0) → ¬point x w := by
  intro A B point val
  refine ⟨imageTwo, ?_, finitePoint, realPoint, localEval, ?_, impossible⟩
  · intro h; have dv := (dyadic 1 0 (Or.inl isUnit_one)).1.mp h
    have b := (fourDvd _).mp dv; rw [map_one] at b
    exact (by decide : ¬((1 : ZMod 8) = 0 ∨ (1 : ZMod 8) = 4)) b
  · intro x w nz sol; have pos := arch nz sol; apply (ofNorm (ne_of_gt pos)).mpr
    exact ⟨Real.sqrt _, 0, by rw [Real.sq_sqrt pos.le]; ring⟩


end HilbertSymbol
