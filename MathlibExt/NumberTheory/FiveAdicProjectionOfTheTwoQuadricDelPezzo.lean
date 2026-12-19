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
# The exceptional 5-adic fiber ratios on a degree-four del Pezzo surface
-/

namespace HilbertSymbol
private abbrev eqs {K : Type*} [CommRing K] (u v x y z : K) :=
  u * v = x ^ 2 - 5 * y ^ 2 ∧ (u + v) * (u + 2 * v) = x ^ 2 - 5 * z ^ 2

private abbrev nz {K : Type*} [Zero K] (u v x y z : K) :=
  u ≠ 0 ∨ v ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0

private noncomputable def pick {K : Type*} [Field K] (a b : K) : K := by
  classical exact if a = 0 then b else a

private noncomputable def arg {K : Type*} [Field K] (u v : K) : K := by
  classical exact if u = 0 ∧ v = 0 then 1 else pick u v * pick (u + v) (u + 2 * v)

private noncomputable def chi {K : Type*} [Field K] [CharZero K] (a : K) : ℤ := by
  classical
    exact
    if h : a = 0 then 0 else hilbertSymbol K (Units.mk0 a h) (Units.mk0 5 (by norm_num))

private lemma unitChi {K : Type*} [Field K] [CharZero K] (a : Kˣ) :
    chi (a : K) = hilbertSymbol K a (Units.mk0 5 (by norm_num)) := by
  simp only [chi, dite_eq_right a.ne_zero]; congr 1; exact Units.ext rfl

private lemma pickNZ {K : Type*} [Field K] {a b : K} (h : a ≠ 0 ∨ b ≠ 0) : pick a b ≠ 0 :=
  by unfold pick; split_ifs <;> tauto

private lemma argNZ {K : Type*} [Field K] (u v : K) : arg u v ≠ 0 := by
  classical
  unfold arg; split_ifs with h
  · exact one_ne_zero
  · apply mul_ne_zero (pickNZ (not_and_or.mp h)); apply pickNZ; by_contra! e; apply h
    constructor
    · linear_combination 2 * e.1 - e.2
    · linear_combination e.2 - e.1

private lemma multiplicative {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (an : a ≠ 0)
    (bn : b ≠ 0) : chi (a * b) = chi a * chi b := by
  let u := Units.mk0 a an
  let v := Units.mk0 b bn
  change chi ((u * v : ℚ_[p]ˣ) : ℚ_[p]) = chi (u : ℚ_[p]) * chi (v : ℚ_[p])
  rw [unitChi, unitChi, unitChi]; exact padicHilbertSymbol.mul_left ..

private lemma equalSigns {p : ℕ} [Fact p.Prime] {a b x y : ℚ_[p]} (an : a ≠ 0)
    (bn : b ≠ 0) (h : a * b = x ^ 2 - 5 * y ^ 2) : chi a = chi b := by
  let u := Units.mk0 a an; let v := Units.mk0 b bn
  let e : ℚ_[p]ˣ := Units.mk0 5 (by norm_num)
  have ok : hilbertSymbol ℚ_[p] (u * v) e = 1 :=
    (hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq (by norm_num : (2 : ℚ_[p]) ≠ 0) _
          _).mpr
      ⟨x, y, h⟩
  change chi (u : ℚ_[p]) = chi (v : ℚ_[p]); rw [unitChi, unitChi]
  change padicHilbertSymbol p u e = padicHilbertSymbol p v e
  change padicHilbertSymbol p (u * v) e = 1 at ok; rw [padicHilbertSymbol.mul_left] at ok
  have h2 := padicHilbertSymbol.sq v e
  linear_combination -(padicHilbertSymbol p u e) * h2 + (padicHilbertSymbol p v e) * ok

private lemma unitRed {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  change _ ↔ x ∉ RingHom.ker PadicInt.toZMod
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not.symm

private lemma splitFive {p : ℕ} [Fact p.Prime] (p5 : p ≠ 5) {a : ℤ_[p]} (au : IsUnit a) :
    chi (a : ℚ_[p]) = 1 := by
  have n5 : IsUnit (5 : ℤ_[p]) := by
    rw [unitRed, map_ofNat]; intro h
    have dv : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h
    exact p5 ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide : Nat.Prime 5)).mp dv)
  obtain ⟨u, rfl⟩ := au; let v := n5.unit
  have five : unitZpToQp v = Units.mk0 (5 : ℚ_[p]) (by norm_num) := by
    apply Units.ext
    change ((v.val : ℤ_[p]) : ℚ_[p]) = 5; rw [n5.unit_spec]; rfl
  rw [show
      chi ((u.val : ℤ_[p]) : ℚ_[p]) = padicHilbertSymbol p (unitZpToQp u) (unitZpToQp v)
      from (unitChi (unitZpToQp u)).trans (by rw [five]; rfl)]
  by_cases two : p = 2
  · subst p
    rw [padicHilbertSymbol.eq_formula_two _ _ 0 0 u v (by simp [unitZpToQp])
        (by simp [unitZpToQp])]
    simp only [Int.natAbs_zero, zero_mul, add_zero]
    rw [show v.val = (5 : ℤ_[2]) from n5.unit_spec, map_ofNat]
    change (-1 : ℤ) ^ (_ * 2) = 1; rw [mul_comm, pow_mul]; norm_num
  · exact hilbert_symbol_units_eq_one_of_odd p two u v

private lemma pickSign {p : ℕ} [Fact p.Prime] (p5 : p ≠ 5) {a b : ℤ_[p]} {x y : ℚ_[p]}
    (pr : IsUnit a ∨ IsUnit b) (h : (a : ℚ_[p]) * b = x ^ 2 - 5 * y ^ 2) :
    chi (pick (a : ℚ_[p]) b) = 1 := by
  classical
  unfold pick; rcases pr with pa | pb
  · rw [ite_eq_right (PadicInt.coe_ne_zero.mpr pa.ne_zero)]; exact splitFive p5 pa
  · by_cases az : (a : ℚ_[p]) = 0
    · rw [ite_eq_left az]; exact splitFive p5 pb
    · rw [ite_eq_right az, equalSigns az (PadicInt.coe_ne_zero.mpr pb.ne_zero) h]
      exact splitFive p5 pb

private lemma scaleEq {K : Type*} [Field K] {u v x y z : K} (h : eqs u v x y z) (c : K) :
    eqs (c * u) (c * v) (c * x) (c * y) (c * z) := by
  constructor <;>
    first
    | linear_combination c ^ 2 * h.1
    | linear_combination c ^ 2 * h.2

private lemma pickScale {K : Type*} [Field K] {c : K} (n : c ≠ 0) (a b : K) :
    pick (c * a) (c * b) = c * pick a b := by
  classical unfold pick; simp only [mul_eq_zero, n, false_or]; split_ifs <;> rfl

private lemma argScale {K : Type*} [Field K] {u v c : K} (n : c ≠ 0)
    (nz : u ≠ 0 ∨ v ≠ 0) : arg (c * u) (c * v) = arg u v * c ^ 2 := by
  classical
  unfold arg
  simp only [mul_eq_zero, n, false_or, ite_eq_right (not_and_or.mpr nz), ← mul_add,
    show c * u + 2 * (c * v) = c * (u + 2 * v) by ring, pickScale n]
  ring

private lemma chiScale {K : Type*} [Field K] [CharZero K] {t c : K} (tn : t ≠ 0)
    (cn : c ≠ 0) : chi (t * c ^ 2) = chi t := by
  let u := Units.mk0 t tn
  let v := Units.mk0 c cn; change chi ((u * v ^ 2 : Kˣ) : K) = chi (u : K)
  rw [unitChi, unitChi]; exact hilbertSymbol.mul_sq_left ..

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

private lemma odd {p : ℕ} [Fact p.Prime] (p5 : p ≠ 5) (u v x y z : ℚ_[p])
    (h : eqs u v x y z) : chi (arg u v) = 1 := by
  classical
  by_cases zero : u = 0 ∧ v = 0
  · rw [arg, ite_eq_left zero, chi, dite_eq_right one_ne_zero]
    exact
      (hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq (by norm_num : (2 : ℚ_[p]) ≠ 0)
            ..).mpr
        ⟨1, 0, by simp⟩
  obtain ⟨c, cn, a, b, ha, hb, pr⟩ := normalize (not_and_or.mp zero)
  have rel := scaleEq h c; rw [← ha, ← hb] at rel
  have prim : IsUnit (a + b) ∨ IsUnit (a + 2 * b) := by
    simp only [unitRed] at *
    by_contra! no; rw [map_add] at no; have e := no.2
    rw [map_add, map_mul, map_ofNat] at e
    apply pr.elim <;> intro t <;> apply t <;>
      first
      | linear_combination 2 * no.1 - e
      | linear_combination e - no.1
  have ne : (a : ℚ_[p]) ≠ 0 ∨ (b : ℚ_[p]) ≠ 0 :=
    pr.imp (fun h => PadicInt.coe_ne_zero.mpr h.ne_zero)
      (fun h => PadicInt.coe_ne_zero.mpr h.ne_zero)
  rw [← chiScale (argNZ u v) cn, ← argScale cn (not_and_or.mp zero), ← ha, ← hb, arg,
    ite_eq_right (not_and_or.mpr ne),
    multiplicative (pickNZ ne)
      (pickNZ
        (by
          change ((a + b : ℤ_[p]) : ℚ_[p]) ≠ 0 ∨ ((a + 2 * b : ℤ_[p]) : ℚ_[p]) ≠ 0
          exact
            prim.imp (fun h => PadicInt.coe_ne_zero.mpr h.ne_zero)
              (fun h => PadicInt.coe_ne_zero.mpr h.ne_zero))),
    pickSign p5 pr rel.1, one_mul]
  exact pickSign p5 prim rel.2

private instance delPezzoFivePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private abbrev Q5 :=
  ℚ_[5]

private abbrev Z5 :=
  ℤ_[5]

private noncomputable abbrev red5 : Z5 →+* ZMod 5 :=
  PadicInt.toZMod

private lemma fiveDvd (a : Z5) : red5 a = 0 ↔ (5 : Z5) ∣ a := by
  change a ∈ RingHom.ker PadicInt.toZMod ↔ _
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]; rfl

private lemma fiveTable :
    ∀ u v x : ZMod 5,
      u * v = x ^ 2 →
        (u + v) * (u + 2 * v) = x ^ 2 → (u = 0 ∧ v = 0 ∧ x = 0) ∨ (u = v ∧ v ≠ 0) :=
  by decide +kernel

private lemma fivePr {a b x y z : Z5} (h : eqs a b x y z)
    (pr : IsUnit a ∨ IsUnit b ∨ IsUnit x ∨ IsUnit y ∨ IsUnit z) :
    red5 a = red5 b ∧ IsUnit b := by
  have e := congrArg red5 h.1; have f := congrArg red5 h.2
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat,
    show (5 : ZMod 5) = 0 by decide, zero_mul, sub_zero] at e f
  rcases fiveTable _ _ _ e f with ⟨a0, b0, x0⟩ | good
  · obtain ⟨a', ha⟩ := (fiveDvd _).mp a0; obtain ⟨b', hb⟩ := (fiveDvd _).mp b0
    obtain ⟨x', hx⟩ := (fiveDvd _).mp x0
    have yy : y ^ 2 = 5 * (x' ^ 2 - a' * b') := by
      apply mul_left_cancel₀ (by norm_num : (5 : Z5) ≠ 0); have eq := h.1
      rw [ha, hb, hx] at eq; linear_combination eq
    have zz : z ^ 2 = 5 * (x' ^ 2 - (a' + b') * (a' + 2 * b')) := by
      apply mul_left_cancel₀ (by norm_num : (5 : Z5) ≠ 0); have eq := h.2
      rw [ha, hb, hx] at eq; linear_combination eq
    have kill {w k : Z5} (hw : w ^ 2 = 5 * k) : red5 w = 0 := by
      have v := congrArg red5 hw
      simpa only [map_pow, map_ofNat, map_mul, show (5 : ZMod 5) = 0 by decide, zero_mul,
        pow_eq_zero_iff (by decide : 2 ≠ 0)] using v
    simp only [unitRed] at pr
    exact
      False.elim
        (pr.elim (fun n => n a0)
          (fun r =>
            r.elim (fun n => n b0)
              (fun r =>
                r.elim (fun n => n x0)
                  (fun r => r.elim (fun n => n (kill yy)) (fun n => n (kill zz))))))
  · exact ⟨good.1, (unitRed _).mpr good.2⟩

private lemma normalizeMany (a : Fin 5 → Q5) (n : ∃ i, a i ≠ 0) :
    ∃ c : Q5, c ≠ 0 ∧ ∃ b : Fin 5 → Z5, (∀ i, (b i : Q5) = c * a i) ∧ ∃ i, IsUnit (b i) := by
  obtain ⟨i, _, maxi⟩ :=
    Finset.exists_max_image Finset.univ (fun j => ‖a j‖) Finset.univ_nonempty
  have ne : a i ≠ 0 := by
    intro e; obtain ⟨j, hj⟩ := n
    have h := maxi j (Finset.mem_univ _); rw [e, norm_zero] at h
    exact (norm_pos_iff.mpr hj).not_ge h
  let b (j : Fin 5) : Z5 :=
    ⟨(a i)⁻¹ * a j, by
      change ‖(a i)⁻¹ * a j‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_eq_div]
      exact (div_le_one (norm_pos_iff.mpr ne)).mpr (maxi j (Finset.mem_univ j))⟩
  exact
    ⟨_, inv_ne_zero ne, b, fun _ => rfl, i,
      (show b i = 1 from Subtype.ext (inv_mul_cancel₀ ne)) ▸ isUnit_one⟩

private lemma normalizeFive (u v x y z : Q5) (hn : nz u v x y z) (h : eqs u v x y z) :
    ∃ c : Q5,
      c ≠ 0 ∧
        ∃ a b : Z5, (a : Q5) = c * u ∧ (b : Q5) = c * v ∧ red5 a = red5 b ∧ IsUnit b := by
  let g : Fin 5 → Q5 := ![u, v, x, y, z]
  have ne : ∃ i, g i ≠ 0 := by
    rcases hn with h | h | h | h | h <;>
      first
      | exact ⟨0, h⟩
      | exact ⟨1, h⟩
      | exact ⟨2, h⟩
      | exact ⟨3, h⟩
      | exact ⟨4, h⟩
  obtain ⟨c, cn, t, ht, i, hi⟩ := normalizeMany g ne
  have eq : eqs (t 0) (t 1) (t 2) (t 3) (t 4) := by
    have e := scaleEq h c
    constructor <;> apply Subtype.ext <;> push_cast <;> simp only [ht] <;>
      first
      | exact e.1
      | exact e.2
  have pr : IsUnit (t 0) ∨ IsUnit (t 1) ∨ IsUnit (t 2) ∨ IsUnit (t 3) ∨ IsUnit (t 4) := by
    fin_cases i <;> tauto
  exact ⟨c, cn, t 0, t 1, ht 0, ht 1, fivePr eq pr⟩

private lemma exceptional (u v x y z : Q5) (hn : nz u v x y z) (h : eqs u v x y z) :
    v ≠ 0 ∧ (∃ k : Z5, u / v = 1 + 5 * (k : Q5)) ∧ chi (arg u v) = -1 := by
  classical
  obtain ⟨c, cn, a, b, ha, hb, ab, bu⟩ := normalizeFive u v x y z hn h
  have bn := PadicInt.coe_ne_zero.mpr bu.ne_zero
  have vn : v ≠ 0 := by intro zero; rw [zero, mul_zero] at hb; exact bn hb
  have db : red5 (a - b) = 0 := by rw [map_sub, ab, sub_self]
  obtain ⟨k, hk⟩ := (fiveDvd _).mp db; let w := bu.unit
  have wb : w.val = b := bu.unit_spec
  have inv : (b : Q5) * ((w⁻¹).val : Q5) = 1 := by
    rw [← wb]
    exact congrArg (fun v : Z5 => (v : Q5)) w.mul_inv
  refine ⟨vn, ⟨k * (w⁻¹).val, ?_⟩, ?_⟩
  · apply (div_eq_iff vn).mpr; apply mul_left_cancel₀ cn
    have eq := congrArg (fun s : Z5 => (s : Q5)) hk
    change (a : Q5) - b = 5 * (k : Q5) at eq
    change c * u = c * ((1 + 5 * ((k : Q5) * ((w⁻¹).val : Q5))) * v); rw [← ha]
    linear_combination
      eq - 5 * (k : Q5) * inv + (1 + 5 * (k : Q5) * ((w⁻¹).val : Q5)) * (hb)
  · have nzb : red5 b ≠ 0 := (unitRed b).mp bu
    have tab :
      ∀ d : ZMod 5, d ≠ 0 → d + d ≠ 0 ∧ (legendreSym 5 ((d * (d + d)).val : ℤ)) = -1 := by
      decide +kernel
    have au : IsUnit a := (unitRed _).mpr (ab ▸ nzb)
    have du : IsUnit (a + b) :=
      (unitRed _).mpr (by change red5 (a + b) ≠ 0; rw [map_add, ab]; exact (tab _ nzb).1)
    have auq := PadicInt.coe_ne_zero.mpr au.ne_zero
    have duq := PadicInt.coe_ne_zero.mpr du.ne_zero
    rw [← chiScale (argNZ u v) cn, ← argScale cn (Or.inr vn), ← ha, ← hb, arg,
      ite_eq_right (not_and_or.mpr (Or.inr bn)), pick, ite_eq_right auq, pick,
      ite_eq_right (show (a : Q5) + b ≠ 0 from duq)]
    let t : Z5ˣ := au.unit * du.unit; have te : t.val = a * (a + b) := by simp [t]
    change chi (((a * (a + b) : Z5) : Q5)) = _
    rw [← te,
      show
        chi ((t : Z5) : Q5) =
          padicHilbertSymbol 5 (unitZpToQp t) (Units.mk0 5 (by norm_num))
        from unitChi (unitZpToQp t)]
    rw [padicHilbertSymbol.eq_formula_of_ne_two (by decide) _ _ 0 1 t 1
        (by simp [unitZpToQp]) (by simp)]
    simp only [Int.zero_mul, Int.natAbs_zero, pow_zero, Int.natAbs_one, pow_one, one_mul,
      mul_one, te, map_mul, map_add]
    exact ab ▸ (tab _ nzb).2

private lemma attain (k : Z5) : ∃ x y z : Q5, eqs (1 + 5 * (k : Q5)) 1 x y z := by
  let t := 1 + 5 * k; let D := 1 + 4 * k + 5 * k ^ 2; let a := 4 * t + 5 * (D + 1) ^ 2
  have residue : red5 a = 4 := by
    dsimp [a, t, D]
    simp only [map_add, map_pow, map_mul, map_one, map_ofNat,
      show (5 : ZMod 5) = 0 by decide, zero_mul, add_zero, mul_one]
  obtain ⟨x, hx⟩ :=
    PadicInt.isSquare_of_isSquare_toZMod (by decide : 5 ≠ 2) (w := a)
      (residue ▸ (by decide : (4 : ZMod 5) ≠ 0))
      (residue ▸ (⟨2, by decide⟩ : IsSquare (4 : ZMod 5)))
  refine ⟨(x : Q5) / 2, ((D : Q5) + 1) / 2, ((D : Q5) - 1) / 2, ?_⟩
  have H := congrArg (fun v : Z5 => (v : Q5)) hx
  change 4 * (1 + 5 * (k : Q5)) + 5 * ((D : Q5) + 1) ^ 2 = (x : Q5) * (x : Q5) at H
  have DD : (D : Q5) = 1 + 4 * (k : Q5) + 5 * (k : Q5) ^ 2 := rfl; rw [DD] at H
  constructor <;> rw [DD] <;> linear_combination H / 4

private lemma locGood (p : ℕ) [hp : Fact p.Prime] (p2 : p ≠ 2) (p5 : p ≠ 5) :
    ∃ u v x y z : ℚ_[p], nz u v x y z ∧ eqs u v x y z := by
  let F := ZMod p
  have f5 : (5 : F) ≠ 0 := fun h =>
    p5
      ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 5)).mp
        ((ZMod.natCast_eq_zero_iff 5 p).mp h))
  have f1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have alternatives : IsSquare (-1 : F) ∨ IsSquare (5 : F) ∨ IsSquare (-5 : F) := by
    by_cases a : IsSquare (-1 : F)
    · exact Or.inl a
    by_cases b : IsSquare (5 : F)
    · exact Or.inr (Or.inl b)
    right; right
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr f5)).mp
    rw [show (-5 : F) = -1 * 5 by ring, map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr a,
      quadraticChar_neg_one_iff_not_isSquare.mpr b]
    norm_num
  have lift (d : ℤ) (nz : (d : F) ≠ 0) (s : IsSquare (d : F)) : ∃ y : ℚ_[p], y ^ 2 = d := by
    obtain ⟨z, hz⟩ :=
      PadicInt.isSquare_of_isSquare_toZMod p2 (w := (d : ℤ_[p])) (by rwa [map_intCast])
        (by rwa [map_intCast])
    refine ⟨z, ?_⟩
    exact
      congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) (show z ^ 2 = (d : ℤ_[p]) by rw [hz, sq])
  rcases alternatives with a | b | c
  · obtain ⟨i, hi⟩ := lift (-1) (by simp) (by simpa using a); norm_num at hi
    exact ⟨1, 1, 1, 0, i, Or.inl one_ne_zero, by constructor <;> norm_num [hi]⟩
  · obtain ⟨s, hs⟩ := lift 5 (by simpa using f5) (by simpa using b); norm_num at hs
    refine ⟨-5, 5, 0, s, 0, Or.inl (by norm_num), ?_⟩; constructor <;> norm_num [hs]
  · obtain ⟨s, hs⟩ := lift (-5) (by simpa using (neg_ne_zero.mpr f5)) (by simpa using c)
    norm_num at hs; refine ⟨5, 0, 0, 0, s, Or.inl (by norm_num), ?_⟩
    constructor <;> norm_num [hs]

private lemma locTwo : ∃ u v x y z : ℚ_[2], nz u v x y z ∧ eqs u v x y z := by
  obtain ⟨a, ha⟩ :=
    PadicInt.isSquare_of_toZModPow_three_eq_one (w := (-15 : ℤ_[2]))
      (by rw [map_neg, map_ofNat]; decide)
  obtain ⟨b, hb⟩ :=
    PadicInt.isSquare_of_toZModPow_three_eq_one (w := (-55 : ℤ_[2]))
      (by rw [map_neg, map_ofNat]; decide)
  have e : (a : ℚ_[2]) ^ 2 = -15 := by
    exact
      congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) (show a ^ 2 = (-15 : ℤ_[2]) by rw [ha, sq])
  have f : (b : ℚ_[2]) ^ 2 = -55 := by
    exact
      congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) (show b ^ 2 = (-55 : ℤ_[2]) by rw [hb, sq])
  refine ⟨5, 20, 5, a, 2 * (b : ℚ_[2]), Or.inl (by norm_num), ?_⟩
  constructor <;> norm_num [e, mul_pow, f]

private lemma points (p : ℕ) [Fact p.Prime] :
    ∃ u v x y z : ℚ_[p], nz u v x y z ∧ eqs u v x y z := by
  by_cases p2 : p = 2
  · subst p; exact locTwo
  by_cases p5 : p = 5
  · subst p; obtain ⟨x, y, z, h⟩ := attain 0
    exact ⟨_, 1, x, y, z, Or.inr (Or.inl one_ne_zero), h⟩
  · exact locGood p p2 p5

private lemma evalp (p : ℕ) [Fact p.Prime] (u v x y z : ℚ_[p]) (hn : nz u v x y z)
    (h : eqs u v x y z) : chi (arg u v) = if p = 5 then -1 else 1 := by
  split_ifs with eq
  · subst p; exact (exceptional _ _ _ _ _ hn h).2.2
  · exact odd eq _ _ _ _ _ h

private lemma arch (u v : ℝ) : chi (arg u v) = 1 := by
  rw [chi, dite_eq_right (argNZ u v)]; apply hilbertSymbol.eq_one_of_isSquare_right
  exact
    ⟨Real.sqrt 5, by
      change (5 : ℝ) = Real.sqrt 5 * Real.sqrt 5
      rw [← sq, Real.sq_sqrt (by norm_num)]⟩

private lemma mapArg {F K : Type*} [Field F] [Field K] (m : F →+* K) (u v : F) :
    m (arg u v) = arg (m u) (m v) := by
  classical
  have pk (a b : F) : m (pick a b) = pick (m a) (m b) := by
    unfold pick; by_cases h : a = 0
    · rw [h, map_zero, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h,
        ite_eq_right (fun z => h (m.injective (z.trans m.map_zero.symm)))]
  unfold arg; by_cases h : u = 0 ∧ v = 0
  · rw [ite_eq_left h, ite_eq_left (by simp [h.1, h.2]), map_one]
  · have n : ¬(m u = 0 ∧ m v = 0) := fun e =>
      h
        ⟨m.injective (e.1.trans m.map_zero.symm),
          m.injective (e.2.trans m.map_zero.symm)⟩
    rw [ite_eq_right h, ite_eq_right n, map_mul, pk, pk, map_add, map_add, map_mul,
      map_ofNat]

private lemma mapEqs {F K : Type*} [Field F] [Field K] (m : F →+* K) {u v x y z : F}
    (h : eqs u v x y z) : eqs (m u) (m v) (m x) (m y) (m z) := by
  constructor <;>
    first
    | simpa only [map_mul, map_pow, map_sub, map_add, map_ofNat] using congrArg m h.1
    | simpa only [map_mul, map_pow, map_sub, map_add, map_ofNat] using congrArg m h.2

private lemma mapNz {F K : Type*} [Field F] [Field K] (m : F →+* K) {u v x y z : F}
    (h : nz u v x y z) : nz (m u) (m v) (m x) (m y) (m z) := by
  have ne {a : F} (n : a ≠ 0) : m a ≠ 0 := fun e =>
    n (m.injective (e.trans m.map_zero.symm))
  rcases h with h | h | h | h | h <;> simp only [nz] <;> tauto

private abbrev fiveU : ℚˣ :=
  Units.mk0 5 (by norm_num)

private noncomputable def localRat (a : ℚˣ) (p : Nat.Primes) : ℤ := by
  letI _intersectionPrime : Fact p.val.Prime := ⟨p.prop⟩
  exact
    padicHilbertSymbol p.val (Units.map (Rat.castHom ℚ_[p.val]).toMonoidHom a)
      (Units.map (Rat.castHom ℚ_[p.val]).toMonoidHom fiveU)

private lemma mapValue {F : Type*} [Field F] [CharZero F] (a : ℚˣ) :
    hilbertSymbol F (Units.map (Rat.castHom F).toMonoidHom a)
        (Units.map (Rat.castHom F).toMonoidHom fiveU) =
      chi ((a : ℚ) : F) := by
  let m := Rat.castHom F
  have h : Units.map m.toMonoidHom fiveU = Units.mk0 5 (by norm_num) :=
    Units.ext (by change m 5 = 5; rw [map_ofNat])
  rw [show Units.map (Rat.castHom F).toMonoidHom fiveU = _ from h]
  exact (unitChi (Units.map m.toMonoidHom a)).symm

private lemma impossible (u v x y z : ℚ) (hn : nz u v x y z) : ¬eqs u v x y z := by
  intro h; let a := Units.mk0 (arg u v) (argNZ u v)
  have ev (p : Nat.Primes) : localRat a p = if p.val = 5 then -1 else 1 := by
    let _intersectionPrime : Fact p.val.Prime := ⟨p.prop⟩; let m := Rat.castHom ℚ_[p.val]
    change hilbertSymbol ℚ_[p.val] _ _ = _; rw [mapValue]; change chi (m (arg u v)) = _
    rw [mapArg]; exact evalp p.val _ _ _ _ _ (mapNz m hn) (mapEqs m h)
  have inf :
    realHilbertSymbol (Units.map (Rat.castHom ℝ).toMonoidHom a)
        (Units.map (Rat.castHom ℝ).toMonoidHom fiveU) =
      1 := by
    change hilbertSymbol ℝ _ _ = _; rw [mapValue]
    change chi (Rat.castHom ℝ (arg u v)) = _; rw [mapArg]; exact arch ..
  let five : Nat.Primes := ⟨5, by decide⟩
  have only : ∏ᶠ p, localRat a p = -1 := by
    rw [finprod_eq_single _ five
        (fun p h => by rw [ev, ite_eq_right (fun e => h (Subtype.ext e))]),
      ev]
    decide
  have prodFormula := (Rat.hilbertSymbol_product_formula a fiveU).2
  change realHilbertSymbol _ _ * (∏ᶠ p, localRat a p) = 1 at prodFormula
  rw [inf, only] at prodFormula; norm_num at prodFormula

/-- **The exact 5-adic projection of a degree-four del Pezzo surface.** For the
intersection $uv=x^2-5y^2$, $(u+v)(u+2v)=x^2-5z^2$ in projective four-space,
every 5-adic point has nonzero $v$. The possible ratios $u/v$ form exactly the ball
$1+5\mathbb Z_5$. All places admit points: away from two and five one can lift a
square root of at least one of minus one, five and minus five, so a point count for
a genus-one hyperplane section is not needed. At two, square roots of minus fifteen
and minus fifty-five give a direct witness.

Use the geometric extension of the quaternion class $(5,(u+v)/u)$ and its equivalent expressions as
norm symbols. Either nonzero member of each of the pairs $(u,v)$ and $(u+v,u+2v)$ may be used,
taking their product since inversion does not change a square class. When both base coordinates
vanish at a point, five is a square and the evaluation is split. On local points the Hilbert sign is
negative precisely at five: the invariant there is one half, and at every other place it is zero.
Hilbert reciprocity thus precludes a rational point. No local solvability or obstruction profile is
assumed.

Source: Bjorn Poonen, [*Rational Points on Varieties*](https://math.mit.edu/~poonen/papers/Qpoints.pdf),
Exercise 8.3(a–d), pp. 253–254. The exact 5-adic ball and the elementary witnesses
away from two and five are deductions. -/
public theorem five_adic_projection_of_the_two_quadric_del_pezzo :
    letI _delPezzoPublicFive : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P {K : Type} [Field K] (u v x y z : K) :=
      (u ≠ 0 ∨ v ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        u * v = x ^ 2 - 5 * y ^ 2 ∧ (u + v) * (u + 2 * v) = x ^ 2 - 5 * z ^ 2
    let val {K : Type} [Field K] [CharZero K] (u v : K) : ℤ := by
      classical
        exact
        let t :=
          if u = 0 ∧ v = 0 then 1
          else (if u = 0 then v else u) * (if u + v = 0 then u + 2 * v else u + v)
        if h : t = 0 then 0
        else hilbertSymbol K (Units.mk0 t h) (Units.mk0 5 (by norm_num))
    (∀ u v x y z : ℚ_[5],
        P u v x y z → v ≠ 0 ∧ ∃ k : ℤ_[5], u / v = 1 + 5 * (k : ℚ_[5])) ∧
      (∀ k : ℤ_[5], ∃ x y z : ℚ_[5], P (1 + 5 * (k : ℚ_[5])) 1 x y z) ∧
        (∀ p : ℕ, [Fact p.Prime] → ∃ u v x y z : ℚ_[p], P u v x y z) ∧
          (∃ u v x y z : ℝ, P u v x y z) ∧
            (∀ p : ℕ,
                [Fact p.Prime] →
                  ∀ u v x y z : ℚ_[p], P u v x y z → val u v = if p = 5 then -1 else 1) ∧
              (∀ u v : ℝ, val u v = 1) ∧ ∀ u v x y z : ℚ, ¬P u v x y z := by
  intro P val
  refine
    ⟨?_, ?_, points, ?_, fun p _ u v x y z h => evalp p u v x y z h.1 h.2, arch,
      fun u v x y z h => impossible u v x y z h.1 h.2⟩
  · intro u v x y z h; have eq := exceptional u v x y z h.1 h.2; exact ⟨eq.1, eq.2.1⟩
  · intro k; obtain ⟨x, y, z, h⟩ := attain k
    exact ⟨x, y, z, Or.inr (Or.inl one_ne_zero), h⟩
  · refine ⟨1, 1, Real.sqrt 6, 1, 0, Or.inl one_ne_zero, ?_, ?_⟩ <;>
        rw [Real.sq_sqrt (by norm_num)] <;>
      norm_num


end HilbertSymbol
