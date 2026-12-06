/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sign balance for differences of shifted linear residues

For prime $p$, $j \ge 1$, and $Q = p^j$, take slopes $g_1,g_2 < Q$ such that
$p$ divides none of $g_1$, $g_2$, and $g_2-g_1$. If $0 \le f_1 \le f_2 < Q$
and $0 < e_1 < e_2 < 1$, then the difference of the shifted residues
$((g_i z + f_i) \bmod Q) + e_i$ has equally many positive and negative values
for $1 \le z < Q$. If $f_1 \equiv 0 \pmod p$ or $f_1 \equiv f_2 \pmod p$,
this also holds after excluding multiples of $p$. For $j=1$ the two ranges coincide.

## References

* R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
  Article A26, pp. 1–53, Theorem 7 (pp. 22–23).
  https://math.colgate.edu/~integers/z26/z26.pdf
-/

open Finset

namespace MetaMathlibExt

-- A unit slope and a translation permute the least residues.
private theorem sum_affine_emod {M : ℕ} [NeZero M] (a b : ℤ) (ha : IsUnit (a : ZMod M)) :
    ∑ z ∈ range M, (a * (z : ℤ) + b) % M = ∑ z ∈ range M, (z : ℤ) := by
  obtain ⟨u, hu⟩ := ha
  let T (z : ℕ) := ((u : ZMod M) * (z : ZMod M) + (b : ZMod M)).val
  have hT (z : ℕ) : ((T z : ℕ) : ZMod M) = (u : ZMod M) * (z : ZMod M) + (b : ZMod M) := by
    simp [T, ZMod.natCast_val, ZMod.cast_id]
  refine sum_bij (fun z _ => T z) (fun z _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_ ?_
  · intro x hx y hy h
    have hxy : (x : ZMod M) = (y : ZMod M) := by
      apply u.mul_right_inj.mp
      apply add_right_cancel (b := (b : ZMod M))
      rw [← hT, ← hT, h]
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hx), ZMod.val_natCast_of_lt (mem_range.mp hy)]
      using congrArg ZMod.val hxy
  · intro y hy
    let x := (↑(u⁻¹) * ((y : ZMod M) - (b : ZMod M)) : ZMod M)
    refine ⟨x.val, mem_range.mpr x.val_lt, ?_⟩
    have hx : (x.val : ZMod M) = x := by simp [ZMod.natCast_val, ZMod.cast_id]
    simp [T, hx, x, ← mul_assoc, ZMod.val_natCast_of_lt (mem_range.mp hy)]
  · intro z _
    rw [← ZMod.val_intCast]
    simp [T, hu]

-- The raw differences sum to zero. Reduction adds the modulus just on negative entries.
private theorem twice_neg_count {M : ℕ} (hM : 0 < M) (g₁ g₂ f₁ f₂ : ℕ)
    (h₁ : IsUnit (g₁ : ZMod M)) (h₂ : IsUnit (g₂ : ZMod M))
    (hsub : IsUnit ((g₂ : ZMod M) - g₁)) :
    2 * ((range M).filter (fun z => (g₂ * z + f₂) % M < (g₁ * z + f₁) % M)).card + 1 = M := by
  let : NeZero M := ⟨hM.ne'⟩
  let r (g f z : ℕ) : ℤ := ((g * z + f) % M : ℕ)
  let D (z : ℕ) := r g₂ f₂ z - r g₁ f₁ z
  let N := (range M).filter (fun z => D z < 0)
  have hs (g f : ℕ) (hg : IsUnit (g : ZMod M)) :
      ∑ z ∈ range M, r g f z = ∑ z ∈ range M, (z : ℤ) := by
    simpa [r, Int.natCast_emod] using sum_affine_emod (M := M) g f (by simpa using hg)
  have hraw : ∑ z ∈ range M, D z = 0 := by
    simp only [D, sum_sub_distrib, hs g₂ f₂ h₂, hs g₁ f₁ h₁, sub_self]
  have hmod : ∑ z ∈ range M, D z % M = ∑ z ∈ range M, (z : ℤ) := by
    calc
      _ = ∑ z ∈ range M, (((g₂ : ℤ) - g₁) * z + ((f₂ : ℤ) - f₁)) % M := by
        apply sum_congr rfl
        intro z _
        have hx (g f : ℕ) : (r g f z : ZMod M) = (g : ZMod M) * z + f := by
          simp [r]
        rw [← ZMod.val_intCast, ← ZMod.val_intCast]
        congr 2
        dsimp only [D]
        push_cast [hx]
        ring
      _ = _ := sum_affine_emod _ _ (by push_cast; exact hsub)
  have hwrap (z : ℕ) : D z % M = D z + if D z < 0 then (M : ℤ) else 0 := by
    have h₀ (g f : ℕ) : 0 ≤ r g f z := by exact Int.natCast_nonneg _
    have hlt (g f : ℕ) : r g f z < (M : ℤ) := Int.ofNat_lt.mpr (Nat.mod_lt _ hM)
    have hb₁ := h₀ g₁ f₁
    have hb₂ := h₀ g₂ f₂
    have hc₁ := hlt g₁ f₁
    have hc₂ := hlt g₂ f₂
    by_cases h : D z < 0
    · rw [ite_eq_left h, Int.emod_eq_add_self_emod]
      apply Int.emod_eq_of_lt <;> dsimp only [D] at * <;> omega
    · rw [ite_eq_right h, add_zero]
      apply Int.emod_eq_of_lt <;> dsimp only [D] at * <;> omega
  have hcount : (∑ z ∈ range M, (z : ℤ)) = (N.card : ℤ) * (M : ℤ) := by
    rw [← hmod]
    simp only [hwrap, sum_add_distrib, hraw, zero_add, ← sum_filter, sum_const, nsmul_eq_mul, N]
  have htotal : (∑ z ∈ range M, (z : ℤ)) * 2 = (M : ℤ) * ((M : ℤ) - 1) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) (sum_range_id_mul_two M)
    have hsum : ((∑ z ∈ range M, z : ℕ) : ℤ) = ∑ z ∈ range M, (z : ℤ) :=
      map_sum (Nat.castAddMonoidHom ℤ) _ _
    simpa only [Nat.cast_mul, hsum, Nat.cast_ofNat, Nat.cast_sub hM, Nat.cast_one] using h
  rw [hcount] at htotal
  have he : (2 * (N.card : ℤ)) * (M : ℤ) = ((M : ℤ) - 1) * (M : ℤ) := by
    calc
      _ = ((N.card : ℤ) * M) * 2 := by ring
      _ = _ := htotal.trans (mul_comm _ _)
  have hN := mul_right_cancel₀ (show (M : ℤ) ≠ 0 by exact_mod_cast hM.ne') he
  have hset : N = (range M).filter (fun z => (g₂ * z + f₂) % M < (g₁ * z + f₁) % M) := by
    ext z
    simp only [N, mem_filter, D, sub_neg, r, Int.ofNat_lt]
  rw [hset] at hN
  omega

private theorem balance_residues {M : ℕ} (hM : 0 < M) (g₁ g₂ f₁ f₂ : ℕ)
    (hf : f₁ ≤ f₂) (hf₂ : f₂ < M) (h₁ : IsUnit (g₁ : ZMod M)) (h₂ : IsUnit (g₂ : ZMod M))
    (hsub : IsUnit ((g₂ : ZMod M) - g₁)) :
    ((Ico 1 M).filter (fun z => (g₁ * z + f₁) % M ≤ (g₂ * z + f₂) % M)).card =
      ((Ico 1 M).filter (fun z => (g₂ * z + f₂) % M < (g₁ * z + f₁) % M)).card := by
  let neg (z : ℕ) := (g₂ * z + f₂) % M < (g₁ * z + f₁) % M
  have hzero : ¬ neg 0 := by
    simp [neg, Nat.mod_eq_of_lt (hf.trans_lt hf₂), Nat.mod_eq_of_lt hf₂, hf]
  have hsets : (range M).filter neg = (Ico 1 M).filter neg := by
    ext z
    simp only [mem_filter, mem_range, mem_Ico]
    cases z with
    | zero => simp [hzero]
    | succ z => simp
  have hneg := twice_neg_count hM g₁ g₂ f₁ f₂ h₁ h₂ hsub
  change 2 * ((range M).filter neg).card + 1 = M at hneg
  rw [hsets] at hneg
  have hall := card_filter_add_card_filter_not (s := Ico 1 M) neg
  rw [Nat.card_Ico] at hall
  have h := show ((Ico 1 M).filter (fun z => ¬ neg z)).card = ((Ico 1 M).filter neg).card by omega
  simpa [neg, not_lt] using h

-- The remainder at a multiple of `p` separates into its quotient and last digit.
private theorem residue_mul (M p g f w : ℕ) (hp : 0 < p) (hM : 0 < M) :
    (g * (w * p) + f) % (M * p) = ((g * w + f / p) % M) * p + f % p := by
  have hlt : ((g * w + f / p) % M) * p + f % p < M * p := by
    calc
      _ < ((g * w + f / p) % M) * p + p := Nat.add_lt_add_left (Nat.mod_lt _ hp) _
      _ = (((g * w + f / p) % M) + 1) * p := by rw [add_mul, one_mul]
      _ ≤ _ := Nat.mul_le_mul_right p (Nat.mod_lt _ hM)
  have hdecomp : g * (w * p) + f = (g * w + f / p) * p + f % p := by
    rw [add_mul, mul_assoc, add_assoc, Nat.div_add_mod']
  have hsmall : f % p < M * p := (Nat.mod_lt _ hp).trans_le (by
    simpa using Nat.mul_le_mul_right p hM)
  rw [hdecomp, Nat.add_mod, Nat.mul_mod_mul_right, Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hlt]

private theorem card_filter_mul {M p : ℕ} (hp : 0 < p) (P : ℕ → Prop) [DecidablePred P] :
    ((Ico 1 (M * p)).filter (fun z => p ∣ z ∧ P z)).card =
      ((Ico 1 M).filter (fun w => P (w * p))).card := by
  symm
  refine card_bij (fun w _ => w * p) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_Ico] at hw ⊢
    exact ⟨⟨Nat.mul_pos hw.1.1 hp, Nat.mul_lt_mul_of_pos_right hw.1.2 hp⟩,
      dvd_mul_left _ _, hw.2⟩
  · intro w _ v _ h
    exact Nat.eq_of_mul_eq_mul_right hp h
  · intro z hz
    simp only [mem_filter, mem_Ico] at hz ⊢
    obtain ⟨w, rfl⟩ := hz.2.1
    rw [mul_comm p w] at hz
    refine ⟨w, ⟨⟨?_, Nat.lt_of_mul_lt_mul_right hz.1.2⟩, hz.2.2⟩, mul_comm _ _⟩
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at hz)

-- Less than one unit of positive offset breaks ties upwards and changes no strict sign.
private theorem offset_lt_iff {a b : ℕ} {e₁ e₂ : ℝ} (h₁ : 0 < e₁) (h : e₁ < e₂) (h₂ : e₂ < 1) :
    (a : ℝ) + e₂ < (b : ℝ) + e₁ ↔ a < b := by
  constructor
  · intro hlt
    by_contra! hab
    have hc : (b : ℝ) ≤ a := by exact_mod_cast hab
    linarith
  · intro hab
    have hc : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith

/-- **Sign balance for differences of shifted linear residues.** Let $p$ be prime, $j \ge 1$ and
$Q = p^j$. Let $g_1, g_2, f_1, f_2$ be natural numbers with $g_1, g_2 < Q$ and $f_1 \le f_2 < Q$
such that $p$ divides none of $g_1$, $g_2$, $g_2 - g_1$, and let $e_1, e_2$ be reals with
$0 < e_1 < e_2 < 1$. For natural $z$ put $c_i(z) = ((g_i z + f_i) \bmod Q) + e_i$ and
$d(z) = c_2(z) - c_1(z)$. Then (a) among $1 \le z \le Q - 1$, the number of $z$ with $d(z) > 0$
equals the number with $d(z) < 0$; and (b) if $f_1 \equiv 0 \pmod p$ or
$f_1 \equiv f_2 \pmod p$, the same holds among the $z$ with $1 \le z \le Q - 1$ and $p \nmid z$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 7 (`integers-2025-A26-thm-7`). -/
public theorem sign_balance_shifted_linear_residues (p j : ℕ) (hp : p.Prime) (hj : 0 < j)
    (g₁ g₂ f₁ f₂ : ℕ) (hg₁ : g₁ < p ^ j)
    (hg₂ : g₂ < p ^ j) (hf : f₁ ≤ f₂) (hf₂ : f₂ < p ^ j) (hcop₁ : ¬ p ∣ g₁)
    (hcop₂ : ¬ p ∣ g₂) (hcop : ¬ (p : ℤ) ∣ (g₂ : ℤ) - g₁) (e₁ e₂ : ℝ) (he₁ : 0 < e₁)
    (he : e₁ < e₂) (he₂ : e₂ < 1) :
    let d : ℕ → ℝ := fun z =>
      ((((g₂ * z + f₂) % p ^ j : ℕ) : ℝ) + e₂) - ((((g₁ * z + f₁) % p ^ j : ℕ) : ℝ) + e₁)
    ((Finset.Icc 1 (p ^ j - 1)).filter (fun z => 0 < d z)).card =
        ((Finset.Icc 1 (p ^ j - 1)).filter (fun z => d z < 0)).card ∧
      (f₁ % p = 0 ∨ f₁ % p = f₂ % p →
        ((Finset.Icc 1 (p ^ j - 1)).filter (fun z => ¬ p ∣ z ∧ 0 < d z)).card =
          ((Finset.Icc 1 (p ^ j - 1)).filter (fun z => ¬ p ∣ z ∧ d z < 0)).card) := by
  intro d
  have hQ : 0 < p ^ j := (Nat.zero_le (max g₁ g₂)).trans_lt (max_lt hg₁ hg₂)
  have hI : Icc 1 (p ^ j - 1) = Ico 1 (p ^ j) := by
    ext z
    simp only [mem_Icc, mem_Ico]
    omega
  have hpos (a b : ℕ) : (b : ℝ) + e₁ < (a : ℝ) + e₂ ↔ b ≤ a := by
    have hn (hba : b ≤ a) : (b : ℝ) ≤ a := by exact_mod_cast hba
    exact ⟨fun h => le_of_not_gt fun hlt =>
      lt_asymm h ((offset_lt_iff he₁ he he₂).mpr hlt),
      fun hba => add_lt_add_of_le_of_lt (hn hba) he⟩
  simp only [d, sub_pos, sub_neg, hI, hpos, offset_lt_iff he₁ he he₂]
  have hunit (k g : ℕ) (h : ¬p ∣ g) : IsUnit (g : ZMod (p ^ k)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right k)
  have hunit_sub (k : ℕ) : IsUnit ((g₂ : ZMod (p ^ k)) - g₁) := by
    let a : ℤ := (g₂ : ℤ) - g₁
    have hnat : ¬p ∣ a.natAbs := fun h => hcop (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
    have hu : IsUnit ((a.natAbs : ℕ) : ZMod (p ^ k)) := hunit k _ hnat
    have h : IsUnit (a : ZMod (p ^ k)) := by
      rcases le_total 0 a with ha | ha
      · rw [Int.eq_natAbs_of_nonneg ha, Int.cast_natCast]
        exact hu
      · rw [Int.eq_neg_natAbs_of_nonpos ha, Int.cast_neg, Int.cast_natCast]
        exact hu.neg
    simpa only [a, Int.cast_sub, Int.cast_natCast] using h
  have hall := balance_residues hQ g₁ g₂ f₁ f₂ hf hf₂
    (hunit j g₁ hcop₁) (hunit j g₂ hcop₂) (hunit_sub j)
  refine ⟨hall, fun hd => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [pow_succ] at hall hf₂ ⊢
  let M := p ^ k
  change f₂ < M * p at hf₂
  have hM : 0 < M := pow_pos hp.pos _
  have hdigit : f₁ % p ≤ f₂ % p := by rcases hd with h | h <;> omega
  let L (z : ℕ) := (g₁ * z + f₁) % (M * p) ≤ (g₂ * z + f₂) % (M * p)
  let S := Ico 1 (M * p)
  have hle (w : ℕ) : L (w * p) ↔ (g₁ * w + f₁ / p) % M ≤ (g₂ * w + f₂ / p) % M := by
    dsimp only [L]
    rw [residue_mul _ _ _ _ _ hp.pos hM, residue_mul _ _ _ _ _ hp.pos hM]
    constructor
    · intro h
      have hdiv := Nat.div_le_div_right (c := p) h
      simpa only [add_comm (_ * p), Nat.add_mul_div_right _ _ hp.pos,
        Nat.div_eq_of_lt (Nat.mod_lt f₁ hp.pos), Nat.div_eq_of_lt (Nat.mod_lt f₂ hp.pos),
        zero_add] using hdiv
    · intro h
      exact Nat.add_le_add (Nat.mul_le_mul_right _ h) hdigit
  have hmul :
      (S.filter (fun z => p ∣ z ∧ L z)).card = (S.filter (fun z => p ∣ z ∧ ¬ L z)).card := by
    rw [card_filter_mul hp.pos, card_filter_mul hp.pos]
    simp only [hle, not_le]
    exact balance_residues hM g₁ g₂ (f₁ / p) (f₂ / p) (Nat.div_le_div_right hf)
      ((Nat.div_lt_iff_lt_mul hp.pos).mpr hf₂) (hunit k g₁ hcop₁) (hunit k g₂ hcop₂) (hunit_sub k)
  have split (P : ℕ → Prop) [DecidablePred P] :
      (S.filter (fun z => p ∣ z ∧ P z)).card + (S.filter (fun z => ¬ p ∣ z ∧ P z)).card =
        (S.filter P).card := by
    simpa only [filter_filter, and_comm] using
      (card_filter_add_card_filter_not (s := S.filter P) (fun z => p ∣ z))
  have hL : (S.filter L).card = (S.filter (fun z => ¬ L z)).card := by
    simpa only [L, S, not_le, M] using hall
  have hleft := split L
  have hright := split (fun z => ¬ L z)
  have hrest : (S.filter (fun z => ¬ p ∣ z ∧ L z)).card =
      (S.filter (fun z => ¬ p ∣ z ∧ ¬ L z)).card := by omega
  simpa only [S, L, M, not_le] using hrest

end MetaMathlibExt
