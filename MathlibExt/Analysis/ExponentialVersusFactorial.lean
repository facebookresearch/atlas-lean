/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.SpecialFunctions.Gamma.TetrationIterateGamma

/-!
# Normalization of power towers

Power towers with distinct real bases above `Real.exp (1 / Real.exp 1)` eventually
have a fixed integer height difference and convergent seeds strictly between one
and the destination base. Adjacent towers bracket each source tower; a bounded
monotone integer offset stabilizes, and the resulting logarithmic seeds converge.

## Main results

* `MetaMathlibExt.exists_tetration_eq_iterate_rpow_eventually` proves eventual
  normalization with a nonnegative shifted height and strict seed bounds.

## References

* Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
  Sequences 28 (2025), Article 25.2.8, Theorem 1 (`jis-2025-25.2.8-thm-1`), quoted from the
  author's earlier paper.
-/

namespace MetaMathlibExt

open Real Filter Topology

private theorem tower_mono {a : ℝ} (ha : 1 < a) :
    StrictMono (fun n : ℕ => (fun x : ℝ => a ^ x)^[n] 1) := by
  exact (Real.strictMono_rpow_of_base_gt_one ha).strictMono_iterate_of_lt_map
    (by simpa only [Real.rpow_one] using ha)

private theorem tower_one_le {a : ℝ} (ha : 1 < a) (n : ℕ) : 1 ≤ ((fun x : ℝ => a ^ x)^[n] 1) :=
  (tower_mono ha).monotone (Nat.zero_le n)

private theorem tower_pos {a : ℝ} (ha : 1 < a) (n : ℕ) : 0 < ((fun x : ℝ => a ^ x)^[n] 1) :=
  zero_lt_one.trans_le (tower_one_le ha n)

private theorem tower_compare {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (n : ℕ) :
    ((fun x : ℝ => a ^ x)^[n] 1) ≤ ((fun x : ℝ => b ^ x)^[n] 1) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    exact ((Real.strictMono_rpow_of_base_gt_one ha).monotone ih).trans
      (Real.rpow_le_rpow (zero_lt_one.trans ha).le hab
        (zero_le_one.trans (tower_one_le (ha.trans_le hab) n)))

private theorem tower_unbounded {a : ℝ} (ha : Real.exp (1 / Real.exp 1) < a) :
    Tendsto (fun n : ℕ => (fun x : ℝ => a ^ x)^[n] 1) atTop atTop := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by positivity)).trans ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  let q := Real.exp 1 * Real.log a
  have hq : 1 < q := by
    have hlog := (Real.lt_log_iff_exp_lt ha0).mpr ha
    simpa only [q, mul_comm (Real.exp 1)] using
      (div_lt_iff₀ (Real.exp_pos 1)).mp hlog
  have hg (x : ℝ) : q * x ≤ a ^ x := by
    simpa only [q, mul_assoc, Real.rpow_def_of_pos ha0] using
      (Real.exp_one_mul_le_exp (x := Real.log a * x))
  have hbound (n : ℕ) : q ^ n ≤ ((fun x : ℝ => a ^ x)^[n] 1) := by
    induction n with
    | zero => simp [Function.iterate_zero_apply]
    | succ n ih =>
      simp only [pow_succ', Function.iterate_succ_apply']
      exact (mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hq).le).trans (hg _)
  apply tendsto_atTop_atTop_of_monotone' (tower_mono ha1).monotone
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hq
  exact hn.not_ge ((hbound n).trans (hC (Set.mem_range_self n)))

private theorem log_iterate_mono {b : ℝ} (hb : 1 < b) (n : ℕ) :
    StrictMonoOn ((Real.logb b)^[n]) (Set.Ici ((fun x : ℝ => b ^ x)^[n] 1)) := by
  induction n with
  | zero => exact strictMonoOn_id
  | succ n ih =>
    intro x hx y hy hxy
    have hpos : 0 < ((fun x : ℝ => b ^ x)^[n + 1] 1) := tower_pos hb _
    have hmin {t : ℝ} (ht : ((fun x : ℝ => b ^ x)^[n + 1] 1) ≤ t) :
        ((fun x : ℝ => b ^ x)^[n] 1) ≤ Real.logb b t := by
      have h := (Real.strictMonoOn_logb hb).monotoneOn hpos (hpos.trans_le ht) ht
      simpa only [Function.iterate_succ_apply',
        Real.logb_rpow (zero_lt_one.trans hb) hb.ne'] using h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (hmin hx) (hmin hy)
      (Real.logb_lt_logb hb (hpos.trans_le hx) hxy)

private theorem tower_shift {a b : ℝ}
    (ha : Real.exp (1 / Real.exp 1) < a) (hb : Real.exp (1 / Real.exp 1) < b) :
    ∃ M : ℕ, ∀ n, ((fun x : ℝ => a ^ x)^[n] 1) ≤ ((fun x : ℝ => b ^ x)^[n + M] 1) := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by positivity)).trans ha
  have hb1 : 1 < b := (Real.one_lt_exp_iff.mpr (by positivity)).trans hb
  by_cases hab : a ≤ b
  · exact ⟨0, fun n => by simpa using tower_compare ha1 hab n⟩
  have hba : b < a := lt_of_not_ge hab
  obtain ⟨hu, L, hL⟩ := iterate_logb_tetration_strictMono_and_converges hb hba
  have hle (n : ℕ) : (Real.logb b)^[n] ((fun x : ℝ => a ^ x)^[n] 1) ≤ L :=
    hu.monotone.ge_of_tendsto hL n
  have hL1 : 1 ≤ L := hle 0
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp (tower_unbounded hb)) L
  have hInv : Function.LeftInverse (Real.logb b) (fun x : ℝ => b ^ x) :=
    fun _ => Real.logb_rpow (zero_lt_one.trans hb1) hb1.ne'
  refine ⟨M, fun n => ?_⟩
  have hpow := (Real.strictMono_rpow_of_base_gt_one hb1).iterate n
  have hdom1 := tower_compare hb1 hba.le n
  have hdom2 : ((fun x : ℝ => b ^ x)^[n] 1) ≤ (fun x : ℝ => b ^ x)^[n] L := hpow.monotone hL1
  have hle' : ((fun x : ℝ => a ^ x)^[n] 1) ≤ (fun x : ℝ => b ^ x)^[n] L := by
    apply ((log_iterate_mono hb1 n).le_iff_le hdom1 hdom2).mp
    rw [hInv.iterate n L]
    exact hle n
  exact hle'.trans (by
    simpa only [Function.iterate_add_apply] using hpow.monotone (hM M le_rfl))

private theorem tower_bracket {a b : ℝ} (ha : 1 < a)
    (hb : Real.exp (1 / Real.exp 1) < b) (n : ℕ) :
    ∃ m, (fun x : ℝ => b ^ x)^[m] 1 ≤ (fun x : ℝ => a ^ x)^[n] 1 ∧
      (fun x : ℝ => a ^ x)^[n] 1 < (fun x : ℝ => b ^ x)^[m + 1] 1 := by
  classical
  have hex : ∃ m, ((fun x : ℝ => a ^ x)^[n] 1) < ((fun x : ℝ => b ^ x)^[m] 1) := by
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (tower_unbounded hb)) ((fun x : ℝ => a ^ x)^[n] 1 + 1)
    exact ⟨m, by linarith [hm m le_rfl]⟩
  have hne : Nat.find hex ≠ 0 := by
    intro h
    have hf := Nat.find_spec hex
    rw [h] at hf
    exact hf.not_ge (tower_one_le ha n)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨m, ?_, by simpa only [hm] using Nat.find_spec hex⟩
  exact le_of_not_gt (Nat.find_min hex (by omega : m < Nat.find hex))

private theorem bracket_seed {a b : ℝ} (hb : 1 < b) (n m : ℕ)
    (hlo : (fun x : ℝ => b ^ x)^[m] 1 ≤ (fun x : ℝ => a ^ x)^[n] 1)
    (hhi : (fun x : ℝ => a ^ x)^[n] 1 < (fun x : ℝ => b ^ x)^[m + 1] 1) :
    1 ≤ (Real.logb b)^[m] ((fun x : ℝ => a ^ x)^[n] 1) ∧
      (Real.logb b)^[m] ((fun x : ℝ => a ^ x)^[n] 1) < b ∧
      (fun x : ℝ => b ^ x)^[m] ((Real.logb b)^[m] ((fun x : ℝ => a ^ x)^[n] 1)) =
        (fun x : ℝ => a ^ x)^[n] 1 := by
  have hInv : Function.LeftInverse (Real.logb b) (fun x : ℝ => b ^ x) :=
    fun _ => Real.logb_rpow (zero_lt_one.trans hb) hb.ne'
  have hm := log_iterate_mono hb m
  have h1 : 1 ≤ (Real.logb b)^[m] ((fun x : ℝ => a ^ x)^[n] 1) := by
    simpa only [hInv.iterate m 1] using hm.monotoneOn le_rfl hlo hlo
  have hnext : ((fun x : ℝ => b ^ x)^[m + 1] 1) = (fun x : ℝ => b ^ x)^[m] b := by
    simp only [Function.iterate_succ_apply, Real.rpow_one]
  have h2 : (Real.logb b)^[m] ((fun x : ℝ => a ^ x)^[n] 1) < b := by
    have h := hm hlo ((tower_mono hb).monotone (Nat.le_succ m)) hhi
    simpa only [hnext, hInv.iterate m b] using h
  refine ⟨h1, h2, ?_⟩
  apply hm.injOn (((Real.strictMono_rpow_of_base_gt_one hb).iterate m).monotone h1) hlo
  exact hInv.iterate m _

private theorem integer_stabilizes (d : ℕ → ℤ) (hd : Monotone d)
    (hb : BddAbove (Set.range d)) : ∃ k : ℤ, ∃ N : ℕ, ∀ n ≥ N, d n = k := by
  obtain ⟨k, ⟨N, hN⟩, hk⟩ := hb.exists_isGreatest_of_nonempty (Set.range_nonempty d)
  refine ⟨k, N, fun n hn => le_antisymm (hk (Set.mem_range_self n)) ?_⟩
  simpa only [hN] using hd hn

/-- **Normalization of power towers.** Let $a, b > e^{1/e}$ be real numbers with $a \ne b$. For
a real number $c$ and $m \ge 0$ let $E_m(b, c)$ be the $m$-fold iterate of $x \mapsto b^x$
starting at $c$ (the tower $b^{b^{\cdots^{c}}}$ with $m$ copies of $b$), and let
$a \uparrow\uparrow n$ be the $n$-fold iterate of $x \mapsto a^x$ starting at $1$. Then there
are a natural number $N$, an integer $k$ and a convergent sequence $(c_n)$ of real numbers such
that for every $n \ge N$ we have $n + k \ge 0$, $1 < c_n < b$ and
$a \uparrow\uparrow n = E_{n+k}(b, c_n)$.

The paper leaves the condition $n + k \ge 0$ implicit.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 1 (`jis-2025-25.2.8-thm-1`), quoted from the
author's earlier paper. -/
public theorem exists_tetration_eq_iterate_rpow_eventually {a b : ℝ}
    (ha : Real.exp (1 / Real.exp 1) < a) (hb : Real.exp (1 / Real.exp 1) < b) (hab : a ≠ b) :
    ∃ N : ℕ, ∃ k : ℤ, ∃ c : ℕ → ℝ, (∃ L : ℝ, Tendsto c atTop (𝓝 L)) ∧
      ∀ n ≥ N, 0 ≤ (n : ℤ) + k ∧ 1 < c n ∧ c n < b ∧
        (fun x : ℝ => a ^ x)^[n] 1 = (fun x : ℝ => b ^ x)^[((n : ℤ) + k).toNat] (c n)
    := by
  classical
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by positivity)).trans ha
  have hb1 : 1 < b := (Real.one_lt_exp_iff.mpr (by positivity)).trans hb
  choose f hf using tower_bracket ha1 hb
  let d (n : ℕ) : ℤ := (f n : ℤ) - (n : ℤ)
  obtain ⟨M, hM⟩ := tower_shift ha hb
  obtain ⟨M', hM'⟩ := tower_shift hb ha
  have hupper (n : ℕ) : d n ≤ M := by
    have h : f n ≤ n + M :=
      (tower_mono hb1).le_iff_le.mp ((hf n).1.trans (hM n))
    dsimp only [d]
    omega
  have hlower (n : ℕ) : -(M' : ℤ) ≤ d n := by
    have h : n < f n + 1 + M' :=
      (tower_mono ha1).lt_iff_lt.mp ((hf n).2.trans_le (hM' (f n + 1)))
    dsimp only [d]
    omega
  have hstable : ∃ k : ℤ, ∃ N : ℕ, ∀ n ≥ N, d n = k := by
    rcases lt_or_gt_of_ne hab with hab | hba
    · have hd : Antitone d := antitone_nat_of_succ_le fun n => by
        have hpow : a ^ ((fun x : ℝ => a ^ x)^[n] 1) < b ^ ((fun x : ℝ => b ^ x)^[f n + 1] 1) :=
          (Real.rpow_lt_rpow (zero_lt_one.trans ha1).le hab (tower_pos ha1 n)).trans
            ((Real.strictMono_rpow_of_base_gt_one hb1) (hf n).2)
        have h : f (n + 1) < f n + 2 := (tower_mono hb1).lt_iff_lt.mp
          ((hf (n + 1)).1.trans_lt (by
            simpa only [Function.iterate_succ_apply', Nat.add_assoc] using hpow))
        dsimp only [d]
        omega
      obtain ⟨k, N, hk⟩ := integer_stabilizes (fun n => -d n)
        (fun _ _ h => neg_le_neg (hd h))
        ⟨(M' : ℤ), by rintro _ ⟨n, rfl⟩; linarith [hlower n]⟩
      exact ⟨-k, N, fun n hn => by have h := hk n hn; omega⟩
    · have hd : Monotone d := monotone_nat_of_le_succ fun n => by
        have hpow : b ^ ((fun x : ℝ => b ^ x)^[f n] 1) < a ^ ((fun x : ℝ => a ^ x)^[n] 1) :=
          ((Real.strictMono_rpow_of_base_gt_one hb1).monotone (hf n).1).trans_lt
            (Real.rpow_lt_rpow (zero_lt_one.trans hb1).le hba (tower_pos ha1 n))
        have hlow : ((fun x : ℝ => b ^ x)^[f n + 1] 1) < ((fun x : ℝ => a ^ x)^[n + 1] 1) := by
          simpa only [Function.iterate_succ_apply'] using hpow
        have h : f n + 1 < f (n + 1) + 1 := (tower_mono hb1).lt_iff_lt.mp
          (hlow.trans (hf (n + 1)).2)
        dsimp only [d]
        omega
      exact integer_stabilizes d hd ⟨(M : ℤ), by rintro _ ⟨n, rfl⟩; exact hupper n⟩
  obtain ⟨k, N, hk⟩ := hstable
  have hnext (n : ℕ) (hn : N ≤ n) : f (n + 1) = f n + 1 := by
    have h := hk n hn
    have h' := hk (n + 1) (by omega)
    dsimp only [d] at h h'
    omega
  let c (n : ℕ) : ℝ := (Real.logb b)^[f n] ((fun x : ℝ => a ^ x)^[n] 1)
  have hseed (n : ℕ) : 1 ≤ c n ∧ c n < b ∧
      (fun x : ℝ => b ^ x)^[f n] (c n) = ((fun x : ℝ => a ^ x)^[n] 1) :=
    bracket_seed hb1 n (f n) (hf n).1 (hf n).2
  have hstep (n : ℕ) (hn : N ≤ n) :
      (a < b → c (n + 1) < c n) ∧ (b < a → c n < c (n + 1)) := by
    have heq : c (n + 1) = (Real.logb b)^[f n] (Real.logb b ((fun x : ℝ => a ^ x)^[n + 1] 1)) := by
      dsimp only [c]
      rw [hnext n hn, Function.iterate_succ_apply]
    have hdom : ((fun x : ℝ => b ^ x)^[f n] 1) ≤ Real.logb b ((fun x : ℝ => a ^ x)^[n + 1] 1) := by
      have h := (Real.strictMonoOn_logb hb1).monotoneOn
        (tower_pos hb1 (f n + 1)) (tower_pos ha1 (n + 1))
        (by simpa only [hnext n hn] using (hf (n + 1)).1)
      simpa only [Function.iterate_succ_apply',
        Real.logb_rpow (zero_lt_one.trans hb1) hb1.ne'] using h
    constructor
    · intro hab
      rw [heq]
      apply (log_iterate_mono hb1 (f n)) hdom (hf n).1
      simp only [Function.iterate_succ_apply']
      change Real.logb b (a ^ ((fun x : ℝ => a ^ x)^[n] 1)) < ((fun x : ℝ => a ^ x)^[n] 1)
      calc
        _ < Real.logb b (b ^ ((fun x : ℝ => a ^ x)^[n] 1)) := Real.logb_lt_logb hb1
          (Real.rpow_pos_of_pos (zero_lt_one.trans ha1) _)
          (Real.rpow_lt_rpow (zero_lt_one.trans ha1).le hab (tower_pos ha1 n))
        _ = _ := Real.logb_rpow (zero_lt_one.trans hb1) hb1.ne'
    · intro hba
      rw [heq]
      apply (log_iterate_mono hb1 (f n)) (hf n).1 hdom
      simp only [Function.iterate_succ_apply']
      change ((fun x : ℝ => a ^ x)^[n] 1) < Real.logb b (a ^ ((fun x : ℝ => a ^ x)^[n] 1))
      calc
        _ = Real.logb b (b ^ ((fun x : ℝ => a ^ x)^[n] 1)) :=
          (Real.logb_rpow (zero_lt_one.trans hb1) hb1.ne').symm
        _ < _ := Real.logb_lt_logb hb1 (Real.rpow_pos_of_pos (zero_lt_one.trans hb1) _)
          (Real.rpow_lt_rpow (zero_lt_one.trans hb1).le hba (tower_pos ha1 n))
  have hconv : ∃ L : ℝ, Tendsto c atTop (𝓝 L) := by
    rcases lt_or_gt_of_ne hab with hab | hba
    · have hc : Antitone (fun j : ℕ => c (j + N)) := antitone_nat_of_succ_le fun j => by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ((hstep (j + N) (by omega)).1 hab).le
      refine ⟨⨅ j, c (j + N), (tendsto_add_atTop_iff_nat N).mp
        (tendsto_atTop_ciInf hc ?_)⟩
      exact ⟨1, by rintro _ ⟨j, rfl⟩; exact (hseed (j + N)).1⟩
    · have hc : Monotone (fun j : ℕ => c (j + N)) := monotone_nat_of_le_succ fun j => by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ((hstep (j + N) (by omega)).2 hba).le
      refine ⟨⨆ j, c (j + N), (tendsto_add_atTop_iff_nat N).mp
        (tendsto_atTop_ciSup hc ?_)⟩
      exact ⟨b, by rintro _ ⟨j, rfl⟩; exact (hseed (j + N)).2.1.le⟩
  refine ⟨N + 1, k, c, hconv, fun n hn => ?_⟩
  have hnk : (n : ℤ) + k = f n := by
    have h := hk n (by omega)
    dsimp only [d] at h
    omega
  have hc1 : 1 < c n := by
    rcases lt_or_gt_of_ne hab with hab | hba
    · exact (hseed (n + 1)).1.trans_lt ((hstep n (by omega)).1 hab)
    · have h := (hstep (n - 1) (by omega)).2 hba
      rw [show n - 1 + 1 = n by omega] at h
      exact (hseed (n - 1)).1.trans_lt h
  refine ⟨by rw [hnk]; positivity, hc1, (hseed n).2.1, ?_⟩
  simpa only [hnk, Int.toNat_natCast] using (hseed n).2.2.symm

end MetaMathlibExt
