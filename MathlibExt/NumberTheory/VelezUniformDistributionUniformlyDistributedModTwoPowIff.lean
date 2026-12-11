/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.UniformDistributionMod
import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceCharacteristicRoots



/-!
# Uniform distribution of recurrences modulo powers of two

For an integer second-order recurrence with odd second coefficient and exponent at least two,
this module proves the coefficient and regularity criterion for uniform distribution modulo
a power of two, together with its ordinary and restricted periods. Necessity of the coefficient
conditions follows by counting residues modulo four and checking the finite recurrence states.
Regularity follows because every residue modulo `2 ^ e` occurs, which excludes both cases of the
irregular divisibility dichotomy. The initial-parity condition then follows from the regularity
criterion modulo two for an even discriminant. Sufficiency follows by doubling shift identities
and proving that each period contains every residue exactly once.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 2.3 (iv) (`integers-2025-A1-thm-2-3`).
-/

namespace MetaMathlibExt

private theorem periodic_count_mul (p : ℕ → Prop) [DecidablePred p] {L : ℕ}
    (hp : Function.Periodic p L) (k : ℕ) : Nat.count p (L * k) = k * Nat.count p L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.count_add, ih, Nat.succ_mul]
    congr 1
    congr 1
    funext n
    simpa [mul_comm, add_comm] using (hp.const_add n).nat_mul_eq k
private theorem residueCount_mul {w : ℕ → ℤ} {m L : ℕ}
    (hp : Function.Periodic (fun n => w n % (m : ℤ)) L) (k : ℕ) (x : ℤ) :
    residueCount w m (L * k) x = k * residueCount w m L x := by
  classical
  simp only [residueCount_eq_card_filter, ← Nat.count_eq_card_filter_range]
  apply periodic_count_mul
  intro n
  change (w (n + L) % (m : ℤ) = x % (m : ℤ)) = (w n % (m : ℤ) = x % (m : ℤ))
  have h := hp n
  dsimp at h
  rw [h]
private theorem identity_count_four (x : ℤ) : residueCount (fun n => n) 4 4 x = 1 := by
  classical
  have hc : ∀ y : ℤ, 0 ≤ y → y < 4 →
      ((Finset.range 4).filter fun n : ℕ => (n : ℤ) % 4 = y).card = 1 := by
    intro y hy hy'
    interval_cases y <;> decide
  exact hc (x % 4) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
private theorem projected_count {w : ℕ → ℤ} {M L : ℕ}
    (hM : 0 < M) (hd : 4 ∣ M) (hcount : ∀ x : ℤ, M * residueCount w M L x = L)
    (x : ℤ) : M * residueCount w 4 L x = (M / 4) * L := by
  classical
  let t : Finset ℕ := (Finset.range M).filter (fun r : ℕ => (r : ℤ) ≡ x [ZMOD 4])
  let f := fun n => (w n % (M : ℤ)).toNat
  have hmod (n : ℕ) : w n ≡ (f n : ℤ) [ZMOD M] := by
    dsimp [f]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact (Int.mod_modEq _ _).symm
  have hlt (n : ℕ) : f n < M := by
    dsimp [f]
    have hnonneg : 0 ≤ w n % (M : ℤ) := Int.emod_nonneg _ (by omega)
    have hh : w n % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ (by omega)
    rw [← Int.toNat_of_nonneg hnonneg] at hh
    exact_mod_cast hh
  have hfiber (r : ℕ) (hr : r ∈ t) :
      ((Finset.range L).filter fun n => f n = r).card = residueCount w M L r := by
    rw [residueCount_eq_card_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      simpa [h] using hmod n
    · intro h
      have hfr := (hmod n).symm.trans h
      change (f n : ℤ) % M = (r : ℤ) % M at hfr
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt n),
        Int.emod_eq_of_lt (by omega)
          (by exact_mod_cast (Finset.mem_range.mp (Finset.mem_filter.mp hr).1))] at hfr
      exact_mod_cast hfr
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (Finset.range L) t f
  have hfilter : ((Finset.range L).filter fun n => f n ∈ t).card = residueCount w 4 L x := by
    rw [residueCount_eq_card_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    simp only [t, Finset.mem_filter, Finset.mem_range, hlt, true_and]
    have hh := (hmod n).of_dvd (by exact_mod_cast hd : (4 : ℤ) ∣ (M : ℤ))
    exact ⟨hh.trans, fun h => hh.symm.trans h⟩
  have ht : t.card = M / 4 := by
    change residueCount (fun n => n) 4 M x = M / 4
    obtain ⟨q, hq⟩ := hd
    have hp : Function.Periodic (fun n : ℕ => (n : ℤ) % 4) 4 := by
      intro n
      simp
    rw [hq, residueCount_mul hp, identity_count_four, mul_one]
    omega
  calc
    M * residueCount w 4 L x = M * ∑ r ∈ t, residueCount w M L r := by
      rw [← hfilter, ← hsum]
      congr 1
      exact Finset.sum_congr rfl hfiber
    _ = ∑ r ∈ t, M * residueCount w M L r := Finset.mul_sum ..
    _ = t.card * L := Finset.sum_const_nat (fun r _ => hcount r)
    _ = (M / 4) * L := by rw [ht]

private def step_four (a b : ZMod 4) (v : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  (v.2, a * v.2 + b * v.1)
private theorem finite_four : ∀ a b : ZMod 4, b = 1 ∨ b = 3 →
    (∀ v, (step_four a b)^[12] v = v) ∧
    (∀ v, (∀ x : ZMod 4,
      ((Finset.range 12).filter fun n => ((step_four a b)^[n] v).1 = x).card =
        ((Finset.range 12).filter fun n => ((step_four a b)^[n] v).1 = 0).card) →
      a = 2 ∧ b = 3) := by decide +kernel
private theorem state_four {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) (n : ℕ) :
    ((w n : ZMod 4), (w (n + 1) : ZMod 4)) =
      (step_four a b)^[n] ((w 0 : ZMod 4), (w 1 : ZMod 4)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [step_four]
    rw [hw]
    simp
private theorem odd_four (b : ℤ) (hb : ¬ (2 : ℤ) ∣ b) :
    (b : ZMod 4) = 1 ∨ (b : ZMod 4) = 3 := by
  have hh : b % 4 = 1 ∨ b % 4 = 3 := by
    have hn : b % 2 ≠ 0 := by intro hz; exact hb (Int.dvd_iff_emod_eq_zero.mpr hz)
    omega
  rcases hh with h | h
  · left; exact (ZMod.intCast_eq_intCast_iff b 1 4).mpr (by simpa [Int.ModEq] using h)
  · right; exact (ZMod.intCast_eq_intCast_iff b 3 4).mpr (by simpa [Int.ModEq] using h)
private theorem period_four_twelve {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) (hb : ¬ (2 : ℤ) ∣ b) :
    Function.Periodic (fun n => w n % 4) 12 := by
  have hb4 := odd_four b hb
  have hf := (finite_four (a : ZMod 4) (b : ZMod 4) hb4).1
  intro n
  have h := state_four hw (n + 12)
  rw [Function.iterate_add_apply, hf, ← state_four hw n] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ 4).mp (congrArg Prod.fst h)

private theorem necessary_coefficients {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {e : ℕ}
    (he : 2 ≤ e) (hb : ¬ (2 : ℤ) ∣ b) (hud : IsUniformlyDistributedMod w (2 ^ e)) :
    a ≡ 2 [ZMOD 4] ∧ b ≡ 3 [ZMOD 4] := by
  classical
  let M := 2 ^ e
  let L := recurrencePeriodMod w M
  have hM : 0 < M := pow_pos (by decide) _
  have hL : 0 < L := hud.1
  have hd : 4 ∣ M := by
    refine ⟨2 ^ (e - 2), ?_⟩
    dsimp [M]
    have ee : e = 2 + (e - 2) := by omega
    calc
      2 ^ e = 2 ^ (2 + (e - 2)) := congrArg (fun t => (2 : ℕ) ^ t) ee
      _ = 4 * 2 ^ (e - 2) := by rw [pow_add]; norm_num
  have hex : Set.Nonempty {l | 0 < l ∧ ∀ n, w (n + l) ≡ w n [ZMOD M]} := by
    by_contra hn
    have hz : L = 0 := by
      dsimp [L, recurrencePeriodMod]
      rw [Set.not_nonempty_iff_eq_empty.mp hn]
      exact Nat.sInf_eq_zero.mpr (Or.inr rfl)
    omega
  have hperM : Function.Periodic (fun n => w n % (M : ℤ)) L := (Nat.sInf_mem hex).2
  have hperL : Function.Periodic (fun n => w n % 4) L := by
    intro n
    have h : w (n + L) ≡ w n [ZMOD M] := hperM n
    exact h.of_dvd (by exact_mod_cast hd : (4 : ℤ) ∣ (M : ℤ))
  have hper12 := period_four_twelve hw hb
  have hcounts (x : ℤ) : residueCount w 4 L x = residueCount w 4 L 0 := by
    apply Nat.eq_of_mul_eq_mul_left hM
    exact (projected_count hM hd hud.2 x).trans (projected_count hM hd hud.2 0).symm
  have hcounts12 (x : ℤ) : residueCount w 4 12 x = residueCount w 4 12 0 := by
    apply Nat.eq_of_mul_eq_mul_left hL
    have hx := residueCount_mul hper12 L x
    have hzero := residueCount_mul hper12 L 0
    rw [mul_comm 12 L, residueCount_mul hperL] at hx hzero
    rw [← hx, ← hzero, hcounts]
  have hfilter (x : ℤ) :
      ((Finset.range 12).filter fun n =>
        ((step_four a b)^[n] ((w 0 : ZMod 4), (w 1 : ZMod 4))).1 = (x : ZMod 4)).card =
      residueCount w 4 12 x := by
    rw [residueCount_eq_card_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [← congrArg Prod.fst (state_four hw n)]
    exact ZMod.intCast_eq_intCast_iff _ _ _
  have hcoeff := (finite_four (a : ZMod 4) (b : ZMod 4) (odd_four b hb)).2
    ((w 0 : ZMod 4), (w 1 : ZMod 4)) (by
      intro x
      obtain ⟨z, hz⟩ : ∃ z : ℤ, (z : ZMod 4) = x := ⟨x.val, by simp⟩
      rw [← hz, hfilter z]
      simpa only [Int.cast_zero] using (hcounts12 z).trans (hfilter 0).symm)
  exact ⟨(ZMod.intCast_eq_intCast_iff a 2 4).mp hcoeff.1,
    (ZMod.intCast_eq_intCast_iff b 3 4).mp hcoeff.2⟩

private theorem double_coefficients {a b q r s : ℤ}
    (ha : 2 ∣ a) (hb : b ≡ 3 [ZMOD 4]) (hq : 2 ∣ q)
    (hr : r ≡ q [ZMOD 2 * q]) (hs : s ≡ 1 + q [ZMOD 2 * q]) :
    a * r ^ 2 + 2 * r * s ≡ 2 * q [ZMOD 4 * q] ∧
      b * r ^ 2 + s ^ 2 ≡ 1 + 2 * q [ZMOD 4 * q] := by
  obtain ⟨α, hα⟩ := ha
  obtain ⟨β, hβ⟩ := Int.modEq_iff_dvd.mp hb.symm
  obtain ⟨t, ht⟩ := hq
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hr.symm
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hs.symm
  have er : r = q * (1 + 2 * u) := by linear_combination hu
  have es : s = 1 + q * (1 + 2 * v) := by linear_combination hv
  have eb : b = 3 + 4 * β := by linear_combination hβ
  constructor
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-(u + t * (α * (1 + 2 * u) ^ 2 + (1 + 2 * u) * (1 + 2 * v))), ?_⟩
    rw [er, es, hα]
    linear_combination -(2 * q * (α * (1 + 2 * u) ^ 2 +
      (1 + 2 * u) * (1 + 2 * v))) * ht
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-(v + q * (1 + v + v ^ 2 + 3 * u + 3 * u ^ 2 +
      β * (1 + 2 * u) ^ 2)), ?_⟩
    rw [er, es, eb]
    ring
private theorem shift_coefficients {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (ha : a ≡ 2 [ZMOD 4]) (hb : b ≡ 3 [ZMOD 4]) (k : ℕ) :
    ∃ r s : ℤ, (∀ n, w (n + 2 ^ (k + 1)) = r * w (n + 1) + s * w n) ∧
      r ≡ 2 ^ (k + 1) [ZMOD 2 ^ (k + 2)] ∧
      s ≡ 1 + 2 ^ (k + 1) [ZMOD 2 ^ (k + 2)] := by
  induction k with
  | zero => exact ⟨a, b, by simpa using hw, by simpa using ha, by simpa using hb⟩
  | succ k ih =>
    obtain ⟨r, s, hshift, hr, hs⟩ := ih
    have hae : (2 : ℤ) ∣ a := by
      have h := ha.of_dvd (by norm_num : (2 : ℤ) ∣ 4)
      exact (Int.modEq_zero_iff_dvd).mp (h.trans (by decide))
    have hq : (2 : ℤ) ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    have hc := double_coefficients hae hb hq
      (by simpa [pow_succ, mul_comm] using hr)
      (by simpa [pow_succ, mul_comm] using hs)
    refine ⟨a * r ^ 2 + 2 * r * s, b * r ^ 2 + s ^ 2, ?_, ?_, ?_⟩
    · intro n
      have heq : n + 2 ^ (k + 1 + 1) = (n + 2 ^ (k + 1)) + 2 ^ (k + 1) := by
        rw [pow_succ]
        omega
      rw [heq, hshift, show n + 2 ^ (k + 1) + 1 = (n + 1) + 2 ^ (k + 1) by omega,
        hshift, hshift, hw]
      ring
    · convert hc.1 using 1 <;> simp only [pow_succ] <;> ring
    · convert hc.2 using 1 <;> simp only [pow_succ] <;> ring

private theorem parity_sum {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (ha : a ≡ 2 [ZMOD 4]) (hb : b ≡ 3 [ZMOD 4])
    (hi : ¬ w 0 ≡ w 1 [ZMOD 2]) (n : ℕ) : w (n + 1) + w n ≡ 1 [ZMOD 2] := by
  have ha2 : a ≡ 0 [ZMOD 2] := (ha.of_dvd (by norm_num)).trans (by decide)
  have hb2 : b ≡ 1 [ZMOD 2] := (hb.of_dvd (by norm_num)).trans (by decide)
  induction n with
  | zero =>
    change w 0 % 2 ≠ w 1 % 2 at hi
    change (w 1 + w 0) % 2 = 1 % 2
    rw [Int.add_emod]
    omega
  | succ n ih =>
    change w (n + 2) + w (n + 1) ≡ 1 [ZMOD 2]
    rw [hw]
    have h := (ha2.mul_right (w (n + 1))).add (hb2.mul_right (w n))
    have h' : a * w (n + 1) + b * w n + w (n + 1) ≡
        w (n + 1) + w n [ZMOD 2] := by
      simpa [add_comm] using h.add_right (w (n + 1))
    exact h'.trans ih
private theorem lifted_shift {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (ha : a ≡ 2 [ZMOD 4]) (hb : b ≡ 3 [ZMOD 4])
    (hi : ¬ w 0 ≡ w 1 [ZMOD 2]) (k n : ℕ) :
    w (n + 2 ^ (k + 1)) ≡ w n + 2 ^ (k + 1) [ZMOD 2 ^ (k + 2)] := by
  obtain ⟨r, s, hshift, hr, hs⟩ := shift_coefficients hw ha hb k
  rw [hshift]
  have h := (hr.mul_right (w (n + 1))).add (hs.mul_right (w n))
  have hp := (parity_sum hw ha hb hi n).mul_left' (c := (2 : ℤ) ^ (k + 1))
  have hp' : (2 : ℤ) ^ (k + 1) * (w (n + 1) + w n) ≡
      2 ^ (k + 1) [ZMOD 2 ^ (k + 2)] := by
    simpa [pow_succ] using hp
  have h' : r * w (n + 1) + s * w n ≡
      w n + 2 ^ (k + 1) * (w (n + 1) + w n) [ZMOD 2 ^ (k + 2)] := by
    convert h using 1; ring
  exact h'.trans (hp'.add_left (w n))

private theorem power_period {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (ha : a ≡ 2 [ZMOD 4]) (hb : b ≡ 3 [ZMOD 4])
    (hi : ¬ w 0 ≡ w 1 [ZMOD 2]) (k n : ℕ) :
    w (n + 2 ^ (k + 1)) ≡ w n [ZMOD 2 ^ (k + 1)] := by
  have h := (lifted_shift hw ha hb hi k n).of_dvd
    (pow_dvd_pow 2 (by omega : k + 1 ≤ k + 2))
  exact h.trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
private theorem power_injective {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (ha : a ≡ 2 [ZMOD 4]) (hb : b ≡ 3 [ZMOD 4])
    (hi : ¬ w 0 ≡ w 1 [ZMOD 2]) (k : ℕ) :
    ∀ i j : ℕ, i < 2 ^ (k + 1) → j < 2 ^ (k + 1) →
      w i ≡ w j [ZMOD 2 ^ (k + 1)] → i = j := by
  induction k with
  | zero =>
    intro i j hi' hj' h
    interval_cases i <;> interval_cases j
    · rfl
    · exact (hi h).elim
    · exact (hi h.symm).elim
    · rfl
  | succ k ih =>
    intro i j hi' hj' h
    let q := 2 ^ (k + 1)
    have hq : 0 < q := pow_pos (by decide) _
    have hip : i < 2 * q := by simpa [q, pow_succ, mul_comm] using hi'
    have hjp : j < 2 * q := by simpa [q, pow_succ, mul_comm] using hj'
    have hper : Function.Periodic (fun n => w n % (q : ℤ)) q := power_period hw ha hb hi k
    have him : w (i % q) ≡ w i [ZMOD q] := hper.map_mod_nat i
    have hjm : w (j % q) ≡ w j [ZMOD q] := hper.map_mod_nat j
    have hmod : i % q = j % q := ih _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
      (him.trans ((h.of_dvd (by simpa [q] using
        (pow_dvd_pow (2 : ℤ) (by omega : k + 1 ≤ k + 1 + 1)))).trans hjm.symm))
    have hrem (t : ℕ) (ht : t < 2 * q) : t % q = if t < q then t else t - q := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hrem i hip, hrem j hjp] at hmod
    by_cases hiq : i < q <;> by_cases hjq : j < q <;>
      simp only [hiq, hjq, ite_true, ite_false] at hmod
    · exact hmod
    · have hij : j = i + q := by omega
      have hl := lifted_shift hw ha hb hi k i
      rw [hij] at h
      have hc := h.trans hl
      have hd : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (k + 1) := by
        convert hc.dvd using 1; ring
      have hn : (2 : ℤ) ^ (k + 2) ≤ 2 ^ (k + 1) := Int.le_of_dvd (by positivity) hd
      have hp : (2 : ℤ) ^ (k + 1) < 2 ^ (k + 2) := by
        simpa using (pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) (by omega : k + 1 < k + 2))
      omega
    · have hij : i = j + q := by omega
      have hl := lifted_shift hw ha hb hi k j
      rw [hij] at h
      have hc := h.symm.trans hl
      have hd : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (k + 1) := by
        convert hc.dvd using 1; ring
      have hn : (2 : ℤ) ^ (k + 2) ≤ 2 ^ (k + 1) := Int.le_of_dvd (by positivity) hd
      have hp : (2 : ℤ) ^ (k + 1) < 2 ^ (k + 2) := by
        simpa using (pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) (by omega : k + 1 < k + 2))
      omega
    · omega

private theorem power_results {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (ha : a ≡ 2 [ZMOD 4]) (hb : b ≡ 3 [ZMOD 4])
    (hi : ¬ w 0 ≡ w 1 [ZMOD 2]) (k : ℕ) :
    IsUniformlyDistributedMod w (2 ^ (k + 1)) ∧
      recurrencePeriodMod w (2 ^ (k + 1)) = 2 ^ (k + 1) ∧
      recurrenceRestrictedPeriodMod w (2 ^ (k + 1)) = 2 ^ (k + 1) := by
  classical
  let m := 2 ^ (k + 1)
  have hm : 0 < m := pow_pos (by decide) _
  have hper : Function.Periodic (fun n => w n % (m : ℤ)) m := power_period hw ha hb hi k
  have hinj := power_injective hw ha hb hi k
  have hbij : Function.Bijective (fun i : Fin m => (w i : ZMod m)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro i j h
      apply Fin.ext
      exact hinj i j i.isLt j.isLt ((ZMod.intCast_eq_intCast_iff _ _ _).mp h)
    · simp [m]
  have hex (x : ℤ) : ∃ i : ℕ, i < m ∧ w i ≡ x [ZMOD m] := by
    obtain ⟨i, hi'⟩ := hbij.2 (x : ZMod m)
    exact ⟨i, i.isLt, (ZMod.intCast_eq_intCast_iff _ _ _).mp hi'⟩
  have hleast := recurrencePeriodMod_isLeast (w := w) ⟨m, hm, hper⟩
  have hl : recurrencePeriodMod w m = m := by
    have hle := hleast.2 ⟨hm, hper⟩
    have hpos := hleast.1.1
    by_contra hne
    have hlt : recurrencePeriodMod w m < m := by omega
    have hzero := hinj _ _ (by omega : 0 < m) hlt (by simpa [m] using (hleast.1.2 0).symm)
    omega
  have hcount (x : ℤ) : residueCount w m m x = 1 := by
    rw [residueCount_eq_card_filter, Finset.card_eq_one_iff_existsUnique]
    obtain ⟨i, hi', hix⟩ := hex x
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', hix⟩, ?_⟩
    intro j hj
    obtain ⟨hj', hjx⟩ := Finset.mem_filter.mp hj
    exact hinj j i (Finset.mem_range.mp hj') hi' (hjx.trans hix.symm)
  have hrestricted : recurrenceRestrictedPeriodMod w m = m := by
    have hmem : m ∈ {f | 0 < f ∧ ∃ M : ℤ, IsCoprime M m ∧
        ∀ n : ℕ, w (n + f) ≡ M * w n [ZMOD m]} :=
      ⟨hm, 1, isCoprime_one_left, fun n => by simpa only [one_mul, Int.ModEq] using hper n⟩
    have hleast' := Nat.sInf_mem ⟨m, hmem⟩
    change 0 < recurrenceRestrictedPeriodMod w m ∧
      (∃ M : ℤ, IsCoprime M m ∧ ∀ n : ℕ,
        w (n + recurrenceRestrictedPeriodMod w m) ≡ M * w n [ZMOD m]) at hleast'
    have hle : recurrenceRestrictedPeriodMod w m ≤ m := Nat.sInf_le hmem
    obtain ⟨M, _, hshift⟩ := hleast'.2
    obtain ⟨i, hi', hiz⟩ := hex 0
    have hzero : w (i + recurrenceRestrictedPeriodMod w m) ≡ 0 [ZMOD m] := by
      simpa using (hshift i).trans (hiz.mul_left M)
    have hred : w ((i + recurrenceRestrictedPeriodMod w m) % m) ≡ 0 [ZMOD m] :=
      (hper.map_mod_nat _).trans hzero
    have hidx := hinj _ i (Nat.mod_lt _ hm) hi' (hred.trans hiz.symm)
    have hmod : i + recurrenceRestrictedPeriodMod w m ≡ i [MOD m] := by
      change (i + recurrenceRestrictedPeriodMod w m) % m = i % m
      simpa [Nat.mod_eq_of_lt hi'] using hidx
    have hd : m ∣ recurrenceRestrictedPeriodMod w m :=
      Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' i (by simpa using hmod))
    exact le_antisymm hle (Nat.le_of_dvd hleast'.1 hd)
  refine ⟨?_, hl, hrestricted⟩
  rw [isUniformlyDistributedMod_iff, hl]
  exact ⟨hm, fun x => by rw [hcount, mul_one]⟩
private theorem uniform_regular_two {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {e : ℕ} (he : 2 ≤ e)
    (hb : ¬ (2 : ℤ) ∣ b) (hud : IsUniformlyDistributedMod w (2 ^ e)) : IsRegularMod w 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : (2 : ℤ) ∣ (2 ^ e : ℕ) := by
    exact_mod_cast (show (2 : ℕ) ∣ 2 ^ e from dvd_pow_self 2 (by omega))
  have hpositive (x : ℤ) : 0 < residueCount w (2 ^ e) (recurrencePeriodMod w (2 ^ e)) x := by
    by_contra h
    have hz : residueCount w (2 ^ e) (recurrencePeriodMod w (2 ^ e)) x = 0 := by omega
    have hc := hud.2 x
    rw [hz, mul_zero] at hc
    have hp := hud.1
    omega
  by_contra hir
  rcases dvd_all_or_not_dvd_all_of_not_isRegularMod hw hb hir with hall | hnone
  · obtain ⟨n, hn⟩ := Finset.card_pos.mp (hpositive 1)
    have hh := (Finset.mem_filter.mp hn).2
    have hn2 : w n ≡ 1 [ZMOD 2] := hh.of_dvd hd
    have hz : w n ≡ 0 [ZMOD 2] := Int.modEq_zero_iff_dvd.mpr (hall n)
    have hc := hz.symm.trans hn2
    norm_num [Int.ModEq] at hc
  · obtain ⟨n, hn⟩ := Finset.card_pos.mp (hpositive 0)
    have hh := (Finset.mem_filter.mp hn).2
    exact hnone n (Int.modEq_zero_iff_dvd.mp (hh.of_dvd hd))

@[expose] public section

/-- **Theorem 2.3 (iv).** For `e ≥ 2` and `b` odd: `w(a, b)` is uniformly distributed modulo
`2ᵉ` iff `2 ∣ D`, `a ≡ 2 (mod 4)`, `b ≡ 3 (mod 4)`, `w₀ ≢ w₁ (mod 2)`, and `w` is `2`-regular.
In this case `h(2ᵉ) = 2ᵉ`, `E(2) = λ(2)/2 = 1`, and `λ(2ᵉ) = 2ᵉ`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 2.3 (iv) (`integers-2025-A1-thm-2-3`). -/
public theorem uniformlyDistributedMod_two_pow_iff
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {e : ℕ} (he : 2 ≤ e)
        (hb : ¬ (2 : ℤ) ∣ b) :
    (IsUniformlyDistributedMod w (2 ^ e) ↔
        (2 : ℤ) ∣ a ^ 2 + 4 * b ∧ a ≡ 2 [ZMOD 4] ∧ b ≡ 3 [ZMOD 4] ∧ ¬ w 0 ≡ w 1 [ZMOD 2] ∧
          IsRegularMod w 2) ∧
      (IsUniformlyDistributedMod w (2 ^ e) →
        recurrenceRestrictedPeriodMod w (2 ^ e) = 2 ^ e ∧ recurrencePeriodMod w 2 / 2 = 1 ∧
          recurrencePeriodMod w (2 ^ e) = 2 ^ e)
    := by
  have hindex : e - 1 + 1 = e := by omega
  have necessary (hud : IsUniformlyDistributedMod w (2 ^ e)) :
      (2 : ℤ) ∣ a ^ 2 + 4 * b ∧ a ≡ 2 [ZMOD 4] ∧ b ≡ 3 [ZMOD 4] ∧
        ¬ w 0 ≡ w 1 [ZMOD 2] ∧ IsRegularMod w 2 := by
    obtain ⟨ha4, hb4⟩ := necessary_coefficients hw he hb hud
    have ha2 : a ≡ 0 [ZMOD 2] := (ha4.of_dvd (by norm_num)).trans (by decide)
    have hD : (2 : ℤ) ∣ a ^ 2 + 4 * b := by
      apply Int.modEq_zero_iff_dvd.mp
      have hfour : (4 : ℤ) ≡ 0 [ZMOD 2] := by decide
      simpa using (ha2.pow 2).add (hfour.mul_right b)
    have hreg := uniform_regular_two hw he hb hud
    exact ⟨hD, ha4, hb4, (isRegularMod_two_iff_of_two_dvd_discr hw hb hD).2.mp hreg, hreg⟩
  refine ⟨⟨necessary, ?_⟩, ?_⟩
  · rintro ⟨_, ha4, hb4, hi, _⟩
    simpa only [hindex] using (power_results hw ha4 hb4 hi (e - 1)).1
  · intro hud
    obtain ⟨_, ha4, hb4, hi, _⟩ := necessary hud
    have hp := power_results hw ha4 hb4 hi (e - 1)
    rw [hindex] at hp
    have htwo : recurrencePeriodMod w 2 = 2 := by
      simpa using (power_results hw ha4 hb4 hi 0).2.1
    exact ⟨hp.2.2, by rw [htwo], hp.2.1⟩

end

end MetaMathlibExt
