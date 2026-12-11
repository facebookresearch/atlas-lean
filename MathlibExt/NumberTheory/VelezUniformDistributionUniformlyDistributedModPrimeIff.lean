/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceDivisibility
import Mathlib.Data.Nat.Periodic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.CharP
public import MathlibExt.NumberTheory.Recurrences.RegularRecurrencePeriods
public import MathlibExt.NumberTheory.Recurrences.UniformDistributionMod


/-!
# Uniform distribution of second-order recurrences modulo a prime

This module proves Theorem 2.3 (i): for an integer sequence satisfying
`w (n + 2) = a * w (n + 1) + b * w n` and a prime `p` with `p ∤ b`, uniform distribution
modulo `p` is equivalent to `p ∣ a² + 4b` and `p`-regularity. In this case the restricted
period is `p` and `E(p) = λ(p)/p` divides `p - 1`; for `p ≥ 3`, `p ∤ a` and
`E(p) = ord_p(a/2)`, while for `p = 2`, `E(p) = 1`.
The proof uses the recurrence matrix to establish discriminant necessity and an affine
repeated-root formula to compute the periods and residue counts, including characteristic two.

## References

* Somer and Křížek, *Generalization of a Theorem of Vélez on
  Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
  25 (2025), Article A1, Theorem 2.3 (i).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem uniformlyDistributedMod_regular
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n)
    {p : ℕ} [Fact p.Prime] (hb : ¬ (p : ℤ) ∣ b) (hu : IsUniformlyDistributedMod w p) :
    IsRegularMod w p := by
  by_contra hi
  rcases dvd_all_or_not_dvd_all_of_not_isRegularMod hw hb hi with h | h
  · have hc : residueCount w p (recurrencePeriodMod w p) 1 = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have he := Int.ModEq.dvd_iff (Finset.mem_filter.mp hn).2
      have hp1 : (p : ℤ) ∣ 1 := he.mp (h n)
      exact (Fact.out : p.Prime).ne_one (Int.natCast_dvd_natCast.mp hp1 |> Nat.dvd_one.mp)
    have hz := hu.2 1
    rw [hc, mul_zero] at hz
    exact Nat.ne_of_gt hu.1 hz.symm
  · have hc : residueCount w p (recurrencePeriodMod w p) 0 = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact h n ((Int.modEq_zero_iff_dvd).mp (Finset.mem_filter.mp hn).2)
    have hz := hu.2 0
    rw [hc, mul_zero] at hz
    exact Nat.ne_of_gt hu.1 hz.symm

private theorem period_mem {w : ℕ → ℤ} {m : ℕ}
    (h : 0 < recurrencePeriodMod w m) :
    0 < recurrencePeriodMod w m ∧
      ∀ n : ℕ, w (n + recurrencePeriodMod w m) ≡ w n [ZMOD m] := by
  exact Nat.sInf_mem (by
    by_contra hn
    have he : {ℓ | 0 < ℓ ∧ ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD m]} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hn
    simp [recurrencePeriodMod, he] at h)

private theorem period_dvd {w : ℕ → ℤ} {m q : ℕ}
    (hl : 0 < recurrencePeriodMod w m) (hq : ∀ n, w (n + q) ≡ w n [ZMOD m]) :
    recurrencePeriodMod w m ∣ q := by
  let l := recurrencePeriodMod w m
  have hf : Function.Periodic (fun n => (w n : ZMod m)) l :=
    fun n => (ZMod.intCast_eq_intCast_iff _ _ _).mpr ((period_mem hl).2 n)
  have hr : ∀ n, w (n + q % l) ≡ w n [ZMOD m] := by
    intro n
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    calc
      (w (n + q % l) : ZMod m) = w ((n + q % l) % l) := (hf.map_mod_nat _).symm
      _ = w ((n + q) % l) := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = w (n + q) := hf.map_mod_nat _
      _ = w n := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hq n)
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have hm : q % l ∈ {ℓ | 0 < ℓ ∧ ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD m]} :=
    ⟨Nat.pos_of_ne_zero hn, hr⟩
  exact Nat.not_le_of_gt (Nat.mod_lt q hl) (Nat.sInf_le hm)

private theorem repeated_root_formula {p : ℕ} [Fact p.Prime]
    {u : ℕ → ZMod p} {r : ZMod p} (hr : r ≠ 0)
    (hu : ∀ n, u (n + 2) = 2 * r * u (n + 1) - r ^ 2 * u n) :
    ∀ n, u n = (u 0 + (u 1 / r - u 0) * (n : ZMod p)) * r ^ n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [div_mul_cancel₀ _ hr]
  | more n hn hn1 =>
    rw [hu, hn, hn1]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_add, pow_one]
    ring

private theorem repeated_root_shift {p : ℕ} [Fact p.Prime]
    {u : ℕ → ZMod p} {r c d : ZMod p} (hr : r ≠ 0) (hd : d ≠ 0)
    (hu : ∀ n, u n = (c + d * (n : ZMod p)) * r ^ n) {l : ℕ} {M : ZMod p} :
    (∀ n, u (n + l) = M * u n) ↔ (l : ZMod p) = 0 ∧ M = r ^ l := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [hu, zero_add, Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one,
      Nat.cast_add, Nat.cast_one, pow_add, pow_one] at h0 h1
    have h1' : (c + d * (1 + (l : ZMod p))) * r ^ l = M * (c + d) := by
      apply mul_right_cancel₀ hr
      linear_combination h1
    have hM : M = r ^ l := by
      have he : d * (M - r ^ l) = 0 := by linear_combination h0 - h1'
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)
    refine ⟨?_, hM⟩
    have he : d * (l : ZMod p) * r ^ l = 0 := by
      rw [hM] at h0
      linear_combination h0
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hr))).resolve_left hd)
  · rintro ⟨hl, rfl⟩ n
    simp only [hu, Nat.cast_add, hl, add_zero, pow_add]
    ring

private theorem repeated_root_count {p e : ℕ} [Fact p.Prime]
    {w : ℕ → ℤ} {r c d : ZMod p} (hr : r ≠ 0) (hd : d ≠ 0)
    (he : 0 < e) (he0 : (e : ZMod p) ≠ 0) (hre : r ^ e = 1)
    (hw : ∀ n, (w n : ZMod p) = (c + d * (n : ZMod p)) * r ^ n) (x : ℤ) :
    residueCount w p (p * e) x = e := by
  have hpow (n : ℕ) : r ^ n = r ^ (n % e) := by
    conv_lhs => rw [← Nat.mod_add_div n e]
    rw [pow_add, pow_mul, hre, one_pow, mul_one]
  have hnq {n : ℕ} (hn : n < p * e) : n / e < p :=
    (Nat.div_lt_iff_lt_mul he).mpr hn
  have hcast {i j : ℕ} (hi : i < p) (hj : j < p)
      (hij : (i : ZMod p) = j) : i = j := by
    have hv := congrArg ZMod.val hij
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hv
  unfold residueCount
  conv_rhs => rw [← Finset.card_range e]
  apply Finset.card_bij (fun n _ => n % e)
  · intro n _
    exact Finset.mem_range.mpr (Nat.mod_lt _ he)
  · intro i hi j hj hij
    obtain ⟨hi, hix⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, hjx⟩ := Finset.mem_filter.mp hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hu : (w i : ZMod p) = w j :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hix.trans hjx.symm)
    rw [hw, hw, hpow i, hpow j, hij] at hu
    have hc : (i : ZMod p) = j := by
      have hcd := mul_right_cancel₀ (pow_ne_zero _ hr) hu
      exact mul_left_cancel₀ hd (add_left_cancel hcd)
    have hq : i / e = j / e := by
      apply hcast (hnq hi') (hnq hj')
      apply mul_left_cancel₀ he0
      apply add_left_cancel (a := ((j % e : ℕ) : ZMod p))
      simpa only [Nat.cast_add, Nat.cast_mul, hij] using
        (show (((i % e + e * (i / e) : ℕ) : ZMod p)) =
          ((j % e + e * (j / e) : ℕ) : ZMod p) by
          simpa only [Nat.mod_add_div] using hc)
    rw [← Nat.mod_add_div i e, ← Nat.mod_add_div j e, hij, hq]
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    let z : ZMod p := (((x : ZMod p) / r ^ k - c) / d - (k : ZMod p)) / (e : ZMod p)
    let n := k + e * z.val
    have hn : n < p * e := by
      calc
        n < e + e * z.val := Nat.add_lt_add_right hk' _
        _ = e * (z.val + 1) := by ring
        _ ≤ e * p := Nat.mul_le_mul_left e (Nat.succ_le_of_lt z.val_lt)
        _ = p * e := Nat.mul_comm _ _
    have hnmod : n % e = k := by simp [n, Nat.add_mod, Nat.mod_eq_of_lt hk']
    have hncast : (n : ZMod p) = (k : ZMod p) + (e : ZMod p) * z := by
      simp [n]
    have hx : (w n : ZMod p) = x := by
      rw [hw, hpow, hnmod, hncast]
      dsimp [z]
      field_simp
      ring
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,
      (ZMod.intCast_eq_intCast_iff _ _ _).mp hx⟩, hnmod⟩

private theorem repeated_root_periods {p : ℕ} [Fact p.Prime]
    {w : ℕ → ℤ} {r c d : ZMod p} (hr : r ≠ 0) (hd : d ≠ 0)
    (hw : ∀ n, (w n : ZMod p) = (c + d * (n : ZMod p)) * r ^ n) :
    recurrencePeriodMod w p = p * orderOf r ∧
      recurrenceRestrictedPeriodMod w p = p ∧ IsUniformlyDistributedMod w p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have he : 0 < orderOf r := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, hp1, ZMod.pow_card_sub_one_eq_one hr⟩)
  have hed : orderOf r ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hr
  have hcop : Nat.Coprime p (orderOf r) :=
    ((Nat.coprime_self_sub_right (Nat.one_le_of_lt hp)).mpr
      (Nat.coprime_one_right p)).of_dvd_right hed
  have he0 : (orderOf r : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff (orderOf r) p]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hcop
  have hcastp : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl p)
  have hshift := @repeated_root_shift p _ (fun n => (w n : ZMod p)) r c d hr hd hw
  have hper : ∀ n, w (n + p * orderOf r) ≡ w n [ZMOD p] := by
    intro n
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa using ((hshift (l := p * orderOf r) (M := 1)).mpr ⟨by simp, by
      rw [pow_mul', pow_orderOf_eq_one, one_pow]⟩ n)
  have hmem : p * orderOf r ∈ {l | 0 < l ∧ ∀ n : ℕ, w (n + l) ≡ w n [ZMOD p]} :=
    ⟨Nat.mul_pos hp he, hper⟩
  have hperiod : recurrencePeriodMod w p = p * orderOf r := by
    apply le_antisymm (Nat.sInf_le hmem)
    have hn : {l | 0 < l ∧ ∀ n : ℕ, w (n + l) ≡ w n [ZMOD p]}.Nonempty := ⟨_, hmem⟩
    have hl := Nat.sInf_mem hn
    have hs := (hshift (M := 1)).mp (fun n => by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hl.2 n))
    have hdvd : p * orderOf r ∣ recurrencePeriodMod w p := hcop.mul_dvd_of_dvd_of_dvd
      ((ZMod.natCast_eq_zero_iff _ _).mp hs.1) (orderOf_dvd_of_pow_eq_one hs.2.symm)
    exact Nat.le_of_dvd hl.1 hdvd
  have hM : IsCoprime ((r ^ p).val : ℤ) (p : ℤ) := by
    apply Nat.isCoprime_iff_coprime.mpr
    apply (ZMod.isUnit_iff_coprime _ _).mp
    simpa using (isUnit_iff_ne_zero.mpr (pow_ne_zero p hr))
  have hres : p ∈ {l | 0 < l ∧ ∃ M : ℤ, IsCoprime M p ∧
      ∀ n : ℕ, w (n + l) ≡ M * w n [ZMOD p]} := by
    refine ⟨hp, (r ^ p).val, hM, fun n => ?_⟩
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa using ((hshift (l := p) (M := r ^ p)).mpr ⟨hcastp, rfl⟩ n)
  have hrestricted : recurrenceRestrictedPeriodMod w p = p := by
    apply le_antisymm (Nat.sInf_le hres)
    have hn : {l | 0 < l ∧ ∃ M : ℤ, IsCoprime M p ∧
        ∀ n : ℕ, w (n + l) ≡ M * w n [ZMOD p]}.Nonempty := ⟨p, hres⟩
    obtain ⟨hl, M, _, hM⟩ := Nat.sInf_mem hn
    have hs := (hshift (M := (M : ZMod p))).mp (fun n => by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hM n))
    exact Nat.le_of_dvd hl ((ZMod.natCast_eq_zero_iff _ _).mp hs.1)
  refine ⟨hperiod, hrestricted, ?_⟩
  rw [IsUniformlyDistributedMod, hperiod]
  exact ⟨Nat.mul_pos hp he, fun x => by
    rw [repeated_root_count hr hd he he0 (pow_orderOf_eq_one r) hw]⟩

private theorem zmod_two_eq_one {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  apply ZMod.val_injective
  have hlt := x.val_lt
  have hv : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero _).mp h)
  change x.val = 1
  omega

private theorem matrix_pow_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (hD : A.discr ≠ 0) : A ^ (p ^ 2) = A := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_two.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp hd).symm
  let : NeZero (2 : ZMod p) := ⟨h2⟩
  let r := A.trace / 2
  let B := A - Matrix.scalar (Fin 2) r
  let δ := A.discr / 4
  have hδ : δ ≠ 0 := div_ne_zero hD (by
    simpa [show (4 : ZMod p) = 2 ^ 2 by ring] using pow_ne_zero 2 h2)
  have hB : B ^ 2 = Matrix.scalar (Fin 2) δ := Matrix.sub_scalar_sq_eq_discr
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hk' : p = 2 * k + 1 := by omega
  have hm : p ^ 2 = 2 * ((p - 1) * (k + 1)) + 1 := by
    rw [hk']
    simp only [Nat.add_sub_cancel]
    ring
  have hpowB : B ^ (p ^ 2) = B := by
    rw [hm, pow_add, pow_mul, hB, ← map_pow, pow_mul, ZMod.pow_card_sub_one_eq_one hδ]
    simp
  have hcomm : Commute (Matrix.scalar (Fin 2) r) B :=
    Matrix.scalar_commute r (fun _ => Commute.all _ _) B
  have hA : A = Matrix.scalar (Fin 2) r + B := by simp [B]
  conv_lhs => rw [hA]
  rw [add_pow_char_pow_of_commute p 2 hcomm, ← map_pow, ZMod.pow_card_pow, hpowB]
  exact hA.symm

private theorem recurrence_period_of_matrix {p : ℕ} [Fact p.Prime]
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    {q : ℕ} (hA : (!![(a : ZMod p), (b : ZMod p); 1, 0] :
      Matrix (Fin 2) (Fin 2) (ZMod p)) ^ q = 1) :
    ∀ n, w (n + q) ≡ w n [ZMOD p] := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod p) := !![(a : ZMod p), (b : ZMod p); 1, 0]
  let u (n : ℕ) : ZMod p := w n
  have hu (n : ℕ) : u (n + 2) = (a : ZMod p) * u (n + 1) + (b : ZMod p) * u n := by
    simpa [u] using congrArg (fun z : ℤ => (z : ZMod p)) (hw n)
  have hs (n : ℕ) : (A ^ n).mulVec ![u 1, u 0] = ![u (n + 1), u n] := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      ext i
      fin_cases i <;> simp [A, Matrix.mulVec, ← hu, Nat.add_assoc]
  intro n
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  change u (n + q) = u n
  have he : (A ^ (n + q)).mulVec ![u 1, u 0] = (A ^ n).mulVec ![u 1, u 0] := by
    rw [pow_add, hA, mul_one]
  rw [hs, hs] at he
  exact congrArg (fun v => v 1) he

private theorem uniformlyDistributedMod_discriminant {p : ℕ} [Fact p.Prime]
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (hb : ¬ (p : ℤ) ∣ b) (hu : IsUniformlyDistributedMod w p) :
    (p : ℤ) ∣ a ^ 2 + 4 * b := by
  by_contra hD
  let A : Matrix (Fin 2) (Fin 2) (ZMod p) := !![(a : ZMod p), (b : ZMod p); 1, 0]
  have hb0 : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hdet : A.det ≠ 0 := by simpa [A, Matrix.det_fin_two] using neg_ne_zero.mpr hb0
  have hD0 : A.discr ≠ 0 := by
    have hz : ((a ^ 2 + 4 * b : ℤ) : ZMod p) ≠ 0 :=
      fun h => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    simpa [A, Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two] using hz
  have hpow : A ^ (p ^ 2) = A := by
    by_cases hp2 : p = 2
    · subst p
      have h4 : (4 : ZMod 2) = 0 := by
        have h2 := ZMod.natCast_self 2
        linear_combination 2 * h2
      have ha0 : (a : ZMod 2) ≠ 0 := by
        simpa [A, Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, h4,
          ZMod.pow_card] using hD0
      have ha : (a : ZMod 2) = 1 := zmod_two_eq_one ha0
      have hb1 : (b : ZMod 2) = 1 := zmod_two_eq_one hb0
      change (!![(a : ZMod 2), (b : ZMod 2); 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ 4 =
        !![(a : ZMod 2), (b : ZMod 2); 1, 0]
      rw [ha, hb1]
      have h3 : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ 3 = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
          linear_combination ZMod.natCast_self 2
      rw [show 4 = 3 + 1 by decide, pow_add, h3, pow_one, one_mul]
    · exact matrix_pow_sq hp2 A hD0
  have hq : 1 ≤ p ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hperiod : A ^ (p ^ 2 - 1) = 1 := by
    calc
      A ^ (p ^ 2 - 1) = A ^ (p ^ 2 - 1) * (A * A⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), mul_one]
      _ = A ^ (p ^ 2) * A⁻¹ := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hq]
      _ = 1 := by rw [hpow, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
  have hl := period_dvd hu.1 (recurrence_period_of_matrix hw hperiod)
  have hpL : p ∣ recurrencePeriodMod w p :=
    ⟨residueCount w p (recurrencePeriodMod w p) 0, (hu.2 0).symm⟩
  have hpq : p ∣ p ^ 2 - 1 := hpL.trans hl
  have hp1 : p ∣ 1 := (Nat.dvd_sub_iff_right hq (dvd_pow_self p two_ne_zero)).mp hpq
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hp1)

private theorem zero_discriminant_coefficients {p : ℕ} [Fact p.Prime]
    {a b : ℤ} (hb : ¬ (p : ℤ) ∣ b) (hD : (p : ℤ) ∣ a ^ 2 + 4 * b) :
    let r : ZMod p := if p = 2 then 1 else (a : ZMod p) * (2 : ZMod p)⁻¹
    r ≠ 0 ∧ (a : ZMod p) = 2 * r ∧ (b : ZMod p) = -r ^ 2 := by
  have hb0 : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hD0 : (a : ZMod p) ^ 2 + 4 * (b : ZMod p) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
  by_cases hp2 : p = 2
  · subst p
    simp only [ite_true]
    have h4 : (4 : ZMod 2) = 0 := by
        have h2 := ZMod.natCast_self 2
        linear_combination 2 * h2
    have ha : (a : ZMod 2) = 0 := by simpa [h4] using hD0
    have hb1 : (b : ZMod 2) = 1 := zmod_two_eq_one hb0
    refine ⟨one_ne_zero, ?_, ?_⟩
    · rw [ha]
      linear_combination -(ZMod.natCast_self 2)
    · rw [hb1]
      linear_combination ZMod.natCast_self 2
  · simp only [hp2, ite_false]
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      exact hp2 ((Nat.prime_two.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp hd).symm
    have ha : (a : ZMod p) = 2 * ((a : ZMod p) * (2 : ZMod p)⁻¹) := by field_simp
    have hb' : (b : ZMod p) = -((a : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by
      field_simp
      linear_combination hD0
    refine ⟨?_, ha, hb'⟩
    intro h
    rw [h, zero_pow two_ne_zero, neg_zero] at hb'
    exact hb0 hb'

private theorem zero_discriminant_periods {p : ℕ} [Fact p.Prime]
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n)
    (hb : ¬ (p : ℤ) ∣ b) (hD : (p : ℤ) ∣ a ^ 2 + 4 * b) (hreg : IsRegularMod w p) :
    let r : ZMod p := if p = 2 then 1 else (a : ZMod p) * (2 : ZMod p)⁻¹
    recurrencePeriodMod w p = p * orderOf r ∧
      recurrenceRestrictedPeriodMod w p = p ∧ IsUniformlyDistributedMod w p := by
  let r : ZMod p := if p = 2 then 1 else (a : ZMod p) * (2 : ZMod p)⁻¹
  obtain ⟨hr, ha, hb'⟩ := zero_discriminant_coefficients hb hD
  change r ≠ 0 at hr
  change (a : ZMod p) = 2 * r at ha
  change (b : ZMod p) = -r ^ 2 at hb'
  let u (n : ℕ) : ZMod p := w n
  have hu (n : ℕ) : u (n + 2) = 2 * r * u (n + 1) - r ^ 2 * u n := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) (hw n)
    simp only [Int.cast_add, Int.cast_mul] at h
    rw [ha, hb'] at h
    simpa only [u, sub_eq_add_neg, neg_mul] using h
  have hf := repeated_root_formula hr hu
  have hd : u 1 / r - u 0 ≠ 0 := by
    intro h
    apply hreg
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow]
    change u 0 * u 2 - u 1 ^ 2 = 0
    rw [hf 1, hf 2, h]
    simp only [zero_mul, add_zero, Nat.cast_one, Nat.cast_ofNat, pow_one]
    ring
  exact repeated_root_periods hr hd hf

/-- **Theorem 2.3 (i).** For a prime `p` with `p ∤ b` and `D = a² + 4b`: `w(a, b)` is uniformly
distributed modulo `p` iff `p ∣ D` and `w` is `p`-regular. In this case `h(p) = p`; if `p ≥ 3` then
`a ≢ 0 (mod p)` and `E(p) = λ(p)/p = ord_p(a/2)`; if `p = 2` then `E(p) = 1`; and `E(p) ∣ p - 1`.
(The equalities `E(p) = ord_p(M_w(p)) = ord_p(α)` and `α ≡ β ≡ a/2` are not formalized.) Here
`w_{n+2} = a w_{n+1} + b w_n`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 2.3 (i) (`integers-2025-A1-thm-2-3`). -/
public theorem uniformlyDistributedMod_prime_iff
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p : ℕ} [Fact p.Prime]
        (hb : ¬ (p : ℤ) ∣ b) :
    let E := recurrencePeriodMod w p / p
    (IsUniformlyDistributedMod w p ↔ (p : ℤ) ∣ a ^ 2 + 4 * b ∧ IsRegularMod w p) ∧
      (IsUniformlyDistributedMod w p →
        recurrenceRestrictedPeriodMod w p = p ∧
          (3 ≤ p → ¬ (p : ℤ) ∣ a ∧ E = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹)) ∧
          (p = 2 → E = 1) ∧ E ∣ p - 1) := by
  let r : ZMod p := if p = 2 then 1 else (a : ZMod p) * (2 : ZMod p)⁻¹
  have hforward (hu : IsUniformlyDistributedMod w p) :
      (p : ℤ) ∣ a ^ 2 + 4 * b ∧ IsRegularMod w p :=
    ⟨uniformlyDistributedMod_discriminant hw hb hu, uniformlyDistributedMod_regular hw hb hu⟩
  refine ⟨⟨hforward, fun h => (zero_discriminant_periods hw hb h.1 h.2).2.2⟩, ?_⟩
  intro hu
  obtain ⟨hD, hreg⟩ := hforward hu
  obtain ⟨hl, hf, _⟩ := zero_discriminant_periods hw hb hD hreg
  have hr := (zero_discriminant_coefficients hb hD).1
  have hE : recurrencePeriodMod w p / p = orderOf r := by
    rw [hl, Nat.mul_div_right _ (Fact.out : p.Prime).pos]
  refine ⟨hf, ?_, ?_, ?_⟩
  · intro hp3
    have hp2 : p ≠ 2 := by omega
    have ha : (a : ZMod p) ≠ 0 := by
      intro h
      simp [hp2, h] at hr
    refine ⟨fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h), ?_⟩
    simpa [r, hp2] using hE
  · intro hp2
    simpa [r, hp2] using hE
  · rw [hE]
    exact ZMod.orderOf_dvd_card_sub_one hr

end

end MetaMathlibExt
