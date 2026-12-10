/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Basic.Denumerable
import Mathlib.Algebra.BigOperators.Fin

/-!
# A sequence with rational shifted reciprocal sums

The original construction below uses that the denominators may repeat. It groups finite
lists into rows: choices in row $d$ have the same sum at every earlier shift, but trace
a nontrivial interval of sums at the next shift.

## References

* V. Kovač and T. Tao, [*On several irrationality problems for Ahmes series*](https://arxiv.org/abs/2406.17593v4),
  Acta Math. Hungar. **175** (2025), 572–608, Theorem 2.11 and §8 (a stronger result).
* UnsolvedMath Contributors, record UM-30006798 (`EP-266`), ulamai/UnsolvedMath v1.8.0,
  CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.ShiftedReciprocalSumIrrationalErdosProblem266Wanted

@[expose] public section

/-- Erdős Problem 266 (Stolarsky's conjecture): for every sequence of positive integers `a n`
with `∑ 1 / a n` convergent there is an integer `t ≥ 1` such that `∑ 1 / (a n + t)` is
irrational. -/
def existsShiftWithIrrationalReciprocalSum : Prop :=
  ∀ a : ℕ → ℕ, (∀ n, 1 ≤ a n) → Summable (fun n => (1 : ℝ) / a n) →
    ∃ t : ℕ, 1 ≤ t ∧ Irrational (∑' n, (1 : ℝ) / (a n + t))

end

namespace Switch

variable {d : ℕ}

private def e (d : ℕ) (j : Fin d) : ℕ := (2 ^ d).factorial * 2 ^ j.val

private def h (S : Finset (Fin d)) : ℕ := 1 + ∑ j ∈ S, e d j

private def cost (S : Finset (Fin d)) : ℕ := ∑ j ∈ S, (j.val + 1) * e d j

private def b (S : Finset (Fin d)) : ℕ := cost (Finset.univ : Finset (Fin d)) - cost S

private lemma e_pos (j : Fin d) : 0 < e d j :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by decide) _)

private lemma h_pos (S : Finset (Fin d)) : 0 < h S := by unfold h; omega

private lemma b_add_cost (S : Finset (Fin d)) :
    b S + cost S = cost (Finset.univ : Finset (Fin d)) :=
  Nat.sub_add_cancel (Finset.sum_le_sum_of_subset (Finset.subset_univ S))

private def bits (S : Finset (Fin d)) : ℕ := ∑ k ∈ S.map Fin.valEmbedding, 2 ^ k

private theorem bits_injective : Function.Injective (bits (d := d)) :=
  (Finset.geomSum_injective (n := 2) le_rfl).comp (Finset.map_injective Fin.valEmbedding)

private theorem bits_lt (S : Finset (Fin d)) : bits S < 2 ^ d := by
  apply Nat.geomSum_lt le_rfl
  intro k hk
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
  exact j.isLt

private theorem h_eq (S : Finset (Fin d)) : h S = 1 + (2 ^ d).factorial * bits S := by
  simp [h, e, bits, Finset.mul_sum]

private theorem coprime_of_bits_lt {S T : Finset (Fin d)} (hlt : bits S < bits T) :
    (h S).Coprime (h T) := by
  let H := (2 ^ d).factorial
  let g := (h S).gcd (h T)
  have hS : g ∣ 1 + H * bits S := h_eq S ▸ Nat.gcd_dvd_left (h S) (h T)
  have hT : g ∣ 1 + H * bits T := h_eq T ▸ Nat.gcd_dvd_right (h S) (h T)
  have hcop : g.Coprime H := (Nat.Coprime.of_dvd_left hS) (by simp)
  have hdiff : g ∣ H * (bits T - bits S) := by
    simpa only [Nat.mul_sub, Nat.add_sub_add_left] using Nat.dvd_sub hT hS
  have hgH : g ∣ H := (hcop.dvd_mul_left.mp hdiff).trans
    (Nat.dvd_factorial (Nat.sub_pos_of_lt hlt) ((Nat.sub_le ..).trans (bits_lt T).le))
  exact (Nat.gcd_eq_left hgH).symm.trans hcop

private lemma h_coprime {S T : Finset (Fin d)} (hne : S ≠ T) : (h S).Coprime (h T) := by
  rcases lt_or_gt_of_ne (bits_injective.ne hne) with h | h
  · exact coprime_of_bits_lt h
  · exact (coprime_of_bits_lt h).symm

private lemma exists_parameters (d : ℕ) : ∃ M C : ℕ, 0 < M ∧ 0 < C ∧
    ∀ S : Finset (Fin d), h S ∣ M ∧ h S ∣ C + b S := by
  classical
  let M := ∏ S : Finset (Fin d), h S
  have hM : 0 < M := Finset.prod_pos fun S _ => h_pos S
  let r (S : Finset (Fin d)) := (h S - 1) * b S
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset r h Finset.univ
    (fun S _ => (h_pos S).ne') (fun _ _ _ _ hne => h_coprime hne)
  refine ⟨M, x + M, hM, by omega, fun S => ?_⟩
  have hm : h S ∣ M := Finset.dvd_prod_of_mem h (Finset.mem_univ S)
  have hr : r S + b S = h S * b S := by
    have h1 := Nat.sub_add_cancel (show 1 ≤ h S from h_pos S)
    simpa [r, Nat.add_mul] using congrArg (· * b S) h1
  have hz : h S ∣ x + b S := Nat.modEq_zero_iff_dvd.mp <|
    ((hx S (Finset.mem_univ S)).add_right (b S)).trans (by
      rw [hr]; exact (dvd_mul_right ..).modEq_zero_nat)
  exact ⟨hm, by simpa [Nat.add_right_comm] using dvd_add hz hm⟩

end Switch

section

open Filter Polynomial Finset
open scoped Topology

private lemma polyShiftRatio {P : ℝ[X]} (hP : P ≠ 0) :
    Tendsto (fun k : ℕ ↦ P.eval ((k + 1 : ℕ) : ℝ) / P.eval (k : ℝ)) atTop (𝓝 1) := by
  let T : ℝ[X] := X + C 1
  have hT : T.degree = 1 := degree_X_add_C _
  have hdeg : (P.comp T).degree = P.degree := by rw [degree_comp (by rw [hT]; decide), hT, mul_one]
  have hlead : (P.comp T).leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [show T.natDegree = 1 from natDegree_X_add_C _]; decide),
      show T.leadingCoeff = 1 from monic_X_add_C _, one_pow, mul_one]
  have hh := (div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [hlead, div_self (leadingCoeff_ne_zero.mpr hP)] at hh
  simpa [Function.comp_def, eval_comp, T] using hh

private lemma orientOfRatio (f : ℕ → ℝ)
    (h : Tendsto (fun k ↦ f (k + 1) / f k) atTop (𝓝 1)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ k in atTop,
      0 < σ * f k ∧ σ * f k ≤ 2 * (σ * f (k + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num))
  let σ : ℝ := if 0 < f N then 1 else -1
  have hn : f N ≠ 0 := by
    intro hz
    have hh := hN N le_rfl
    norm_num [hz] at hh
  have hbase : 0 < σ * f N := by
    dsimp [σ]; split_ifs with hpos
    · simpa using hpos
    · simpa using lt_of_le_of_ne (not_lt.mp hpos) hn
  have hstep (k : ℕ) (hk : N ≤ k) (hp : 0 < σ * f k) : σ * f k < 2 * (σ * f (k + 1)) := by
    have hh := mul_lt_mul_of_pos_right (hN k hk) hp
    have hfk : f k ≠ 0 := right_ne_zero_of_mul hp.ne'
    rw [show f (k + 1) / f k * (σ * f k) = σ * f (k + 1) by field_simp] at hh
    linarith
  have hp (k : ℕ) (hk : N ≤ k) : 0 < σ * f k := by
    induction k, hk using Nat.le_induction with
    | base => exact hbase
    | succ k hk ih => linarith [hstep k hk ih]
  exact ⟨σ, by dsimp [σ]; split_ifs <;> simp, eventually_atTop.2
    ⟨N, fun k hk ↦ ⟨hp k hk, (hstep k hk (hp k hk)).le⟩⟩⟩

private lemma reciprocalSwitch_eventually (ι : Type*) [Fintype ι]
    (b : ι) (a c : ι → ℝ) (hab : a b ≠ 0) (hc : ∀ i, 0 ≤ c i)
    (hmin : ∀ i, i ≠ b → c b < c i) (M : ℕ) (hM : 0 < M) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ k : ℕ in atTop,
      0 < σ * (∑ i, a i / ((M : ℝ) * (k : ℝ) ^ 2 + c i)) ∧
      σ * (∑ i, a i / ((M : ℝ) * (k : ℝ) ^ 2 + c i)) ≤
        2 * (σ * (∑ i, a i / ((M : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 + c i))) := by
  classical
  let L (i : ι) : ℝ[X] := X + C (c i)
  let P : ℝ[X] := ∑ i, C (a i) * ∏ j ∈ univ.erase i, L j
  let Q : ℝ[X] := ∏ j, L j
  have hP : P ≠ 0 := by
    have h : P.eval (-c b) ≠ 0 := by
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, L, eval_add, eval_X]
      rw [Finset.sum_eq_single b]
      · apply mul_ne_zero hab (prod_ne_zero_iff.mpr ?_)
        intro j hj; exact ne_of_gt (by linarith [hmin j (mem_erase.mp hj).1])
      · intro i _ hi
        rw [Finset.prod_eq_zero (mem_erase.mpr ⟨hi.symm, mem_univ _⟩) (by simp), mul_zero]
      · simp
    intro hp; simp [hp] at h
  have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ (monic_X_add_C (c i)).ne_zero
  let B : ℝ[X] := C (M : ℝ) * X ^ 2
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hB : B.natDegree ≠ 0 := by dsimp [B]; rw [natDegree_C_mul hm]; simp
  have comp_ne (p : ℝ[X]) (hp : p ≠ 0) : p.comp B ≠ 0 := by
    rw [← leadingCoeff_ne_zero, leadingCoeff_comp hB]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr
      (by intro h; simp [h] at hB)))
  have heval (k : ℕ) (hk : 0 < k) :
      (P.comp B).eval (k : ℝ) / (Q.comp B).eval (k : ℝ) =
        ∑ i, a i / ((M : ℝ) * (k : ℝ) ^ 2 + c i) := by
    let x : ℝ := M * (k : ℝ) ^ 2
    have hx (i : ι) : 0 < x + c i := add_pos_of_pos_of_nonneg (by dsimp [x]; positivity) (hc i)
    simp only [eval_comp, B, eval_mul, eval_C, eval_pow, eval_X, P, Q, eval_finsetSum,
      eval_prod, L, eval_add, Finset.sum_div]
    apply sum_congr rfl; intro i _
    change (a i * ∏ j ∈ univ.erase i, (x + c j)) / (∏ j, (x + c j)) = a i / (x + c i)
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact mul_div_mul_right _ _ (prod_ne_zero_iff.mpr fun j _ ↦ (hx j).ne')
  apply orientOfRatio
  have hh := (polyShiftRatio (comp_ne P hP)).div (polyShiftRatio (comp_ne Q hQ)) one_ne_zero
  apply (show Tendsto _ _ (𝓝 (1 : ℝ)) from (by simpa only [div_one] using hh)).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [← heval k hk, ← heval (k + 1) (by omega)]
  exact div_div_div_comm _ _ _ _

end

section

open Filter

private theorem exists_summable_shift {f : ℕ → ℕ → ℝ} (hpos : ∀ d k, 0 ≤ f d k)
    (hf : ∀ d, Summable (f d)) (K : ℕ → ℕ) :
    ∃ N : ℕ → ℕ, (∀ d, K d ≤ N d) ∧ Summable (fun z : ℕ × ℕ => f z.1 (z.2 + N z.1)) := by
  have htail (d : ℕ) : ∃ n, K d ≤ n ∧ (∑' k, f d (k + n)) < (1 / 2 : ℝ) ^ d := by
    exact ((eventually_ge_atTop (K d)).and ((tendsto_sum_nat_add (f d)).eventually_lt_const
      (show 0 < (1 / 2 : ℝ) ^ d by positivity))).exists
  choose N hK hN using htail
  refine ⟨N, hK, (summable_prod_of_nonneg (fun z => hpos z.1 (z.2 + N z.1))).2 ⟨?_, ?_⟩⟩
  · exact fun d => (summable_nat_add_iff (N d)).2 (hf d)
  · exact Summable.of_nonneg_of_le (fun d => tsum_nonneg fun k => hpos d (k + N d))
      (fun d => (hN d).le) (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private theorem row_summable_of_quad (f : ℕ → ℝ) (C : ℝ) (h : ∀ n, 0 ≤ f n)
    (hlim : ∀ n : ℕ, 0 < n → f n ≤ C / (n : ℝ) ^ 2) : Summable f := by
  have hs := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left C
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (h n), div_eq_mul_inv] using hlim n hn

end

section

open Filter
open scoped Topology

private theorem hasSum_binary_subseries {w : ℕ → ℝ} (hs : Summable w)
    (hw : ∀ k, 0 ≤ w k) (hd : ∀ k, w k ≤ 2 * w (k + 1))
    {y : ℝ} (hy : y ∈ Set.Icc 0 (∑' k, w k)) :
    ∃ c : ℕ → Bool, HasSum (fun k ↦ if c k then w k else 0) y := by
  classical
  let T k := ∑' n : ℕ, w (n + k)
  have hsT (k : ℕ) : Summable (fun n ↦ w (n + k)) := (summable_nat_add_iff k).2 hs
  have hT (k : ℕ) : T k = w k + T (k + 1) := by
    simpa [T, Nat.add_right_comm, Nat.add_assoc] using (hsT k).tsum_eq_zero_add
  -- Summing the adjacent - term inequalities gives T(k) ≤ 2 T(k + 1).
  have hover (k : ℕ) : w k ≤ T (k + 1) := by
    have h := (hsT k).tsum_le_tsum (g := fun n ↦ 2 * w (n + (k + 1)))
      (fun n ↦ by simpa [Nat.add_assoc] using hd (n + k)) ((hsT (k + 1)).mul_left 2)
    rw [tsum_mul_left] at h
    change T k ≤ 2 * T (k + 1) at h
    linarith [hT k]
  let r : ℕ → ℝ := Nat.rec (motive := fun _ ↦ ℝ) y (fun k (z : ℝ) ↦ if w k ≤ z then z - w k else z)
  let d : ℕ → ℝ := fun k ↦ if w k ≤ r k then w k else 0
  have hrec (k : ℕ) : r (k + 1) = r k - d k := by
    change (if w k ≤ r k then r k - w k else r k) = _
    by_cases h : w k ≤ r k <;> simp [d, h]
  have hbound (k : ℕ) : 0 ≤ r k ∧ r k ≤ T k := by
    induction k with
    | zero => simpa [r, T] using hy
    | succ k ih =>
      rw [hrec]
      by_cases h : w k ≤ r k
      · simp only [d, ite_eq_left h]
        exact ⟨sub_nonneg.mpr h, by linarith [ih.2, hT k]⟩
      · simp only [d, ite_eq_right h, sub_zero]
        exact ⟨ih.1, (le_of_not_ge h).trans (hover k)⟩
  have hr : Tendsto r atTop (𝓝 0) := squeeze_zero (fun k ↦ (hbound k).1)
    (fun k ↦ (hbound k).2) (tendsto_sum_nat_add w)
  have hsum (n : ℕ) : ∑ k ∈ Finset.range n, d k = y - r n := by
    induction n with
    | zero => simp [r]
    | succ n ih => rw [Finset.sum_range_succ, ih, hrec]; ring
  have hnonneg (k : ℕ) : 0 ≤ d k := by unfold d; split <;> simp [hw]
  have hdy : HasSum d y := (hasSum_iff_tendsto_nat_of_nonneg hnonneg y).2 <| by
    simp only [hsum]
    simpa using (tendsto_const_nhds (x := y)).sub hr
  exact ⟨fun k ↦ decide (w k ≤ r k), by simpa [d] using hdy⟩

/-- Binary choices between two summable nonnegative sequences with positive gaps that
shrink by at most a factor of two attain every value between the two distinct endpoint sums. -/
private theorem binaryChoice_covers_Icc {a b : ℕ → ℝ} (_ha : ∀ k, 0 ≤ a k) (_hb : ∀ k, 0 ≤ b k)
    (hsa : Summable a) (hsb : Summable b) (hpos : ∀ k, 0 < b k - a k)
    (hstep : ∀ k, b k - a k ≤ 2 * (b (k + 1) - a (k + 1))) :
    (∑' k, a k) < (∑' k, b k) ∧ ∀ x ∈ Set.Icc (∑' k, a k) (∑' k, b k),
      ∃ choose : ℕ → Bool, HasSum (fun k ↦ if choose k then b k else a k) x := by
  refine ⟨hsa.tsum_lt_tsum (fun k ↦ (sub_pos.mp (hpos k)).le) (sub_pos.mp (hpos 0)) hsb, ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := hasSum_binary_subseries (hsb.sub hsa) (fun k ↦ (hpos k).le) hstep
    (y := x - ∑' k, a k) ⟨sub_nonneg.mpr hx.1, by rw [hsb.tsum_sub hsa]; linarith [hx.2]⟩
  refine ⟨c, ?_⟩
  convert hsa.hasSum.add hc using 1
  · funext k; cases c k <;> simp
  · abel

end

section

/-- Choose the switches in all rows so that every coordinate sum is rational. At coordinate
`d` the choices in its own row fill an open interval, while later rows have fixed entries. -/
private theorem exists_bool_rows_rational_tsum (V : ℕ → ℕ → Bool → ℕ → ℝ) (W : ℕ → ℕ → ℝ)
    (hW : Summable (fun z : ℕ × ℕ => W z.1 z.2))
    (hV : ∀ d k b t, 0 ≤ V d k b t ∧ V d k b t ≤ W d k)
    (hfixed : ∀ d k t, t < d → V d k false t = V d k true t)
    (hinterval : ∀ d, ∃ l u : ℝ, l < u ∧ ∀ y ∈ Set.Ioo l u,
      ∃ b : ℕ → Bool, (∑' k, V d k (b k) d) = y) :
    ∃ B : ℕ → ℕ → Bool, ∀ t, ∃ q : ℚ, (∑' z : ℕ × ℕ, V z.1 z.2 (B z.1 z.2) t) = (q : ℝ) := by
  classical
  let row (d : ℕ) (b : ℕ → Bool) (t : ℕ) := ∑' k, V d k (b k) t
  -- At stage `t`, all rows other than `t` contribute an amount determined by the past.
  let other (t : ℕ) (past : (e : ℕ) → e < t → ℕ → Bool) (e : ℕ) :=
    if h : e < t then row e (past e h) t else if e = t then 0 else row e (fun _ => false) t
  have step (t : ℕ) (past : (e : ℕ) → e < t → ℕ → Bool) :
      ∃ b : ℕ → Bool, ∃ q : ℚ, (∑' e, other t past e) + row t b t = (q : ℝ) := by
    let c := ∑' e, other t past e
    obtain ⟨l, u, hlu, hit⟩ := hinterval t
    obtain ⟨q, hql, hqu⟩ := exists_rat_btwn (add_lt_add_left hlu c)
    obtain ⟨b, hb⟩ := hit ((q : ℝ) - c) ⟨by linarith, by linarith⟩
    refine ⟨b, q, ?_⟩
    change c + (∑' k, V t k (b k) t) = (q : ℝ)
    rw [hb]
    ring
  choose pick rat hpick using step
  let B : ℕ → ℕ → Bool := Nat.lt_wfRel.wf.fix pick
  have hB (t : ℕ) : B t = pick t (fun e _ => B e) := Nat.lt_wfRel.wf.fix_eq pick t
  refine ⟨B, fun t => ⟨rat t (fun e _ => B e), ?_⟩⟩
  have hs : Summable (fun z : ℕ × ℕ => V z.1 z.2 (B z.1 z.2) t) :=
    Summable.of_nonneg_of_le (fun z => (hV _ _ _ _).1) (fun z => (hV _ _ _ _).2) hW
  have hr : Summable (fun e => row e (B e) t) := hs.prod
  have hother (e : ℕ) : other t (fun d _ => B d) e = if e = t then 0 else row e (B e) t := by
    rcases lt_trichotomy e t with h | rfl | h
    · simp [other, h, h.ne]
    · simp [other]
    · simp only [other, not_lt_of_gt h, ↓reduceDIte, h.ne', ↓reduceIte]
      apply tsum_congr
      intro k
      cases B e k with
      | false => rfl
      | true => exact hfixed e k t h
  calc
    (∑' z : ℕ × ℕ, V z.1 z.2 (B z.1 z.2) t) = ∑' e, row e (B e) t := hs.tsum_prod
    _ = (∑' e, if e = t then 0 else row e (B e) t) + row t (B t) t := by
      rw [add_comm]
      exact hr.tsum_eq_add_tsum_ite t
    _ = (∑' e, other t (fun d _ => B d) e) + row t (B t) t := by simp_rw [hother]
    _ = (rat t (fun e _ => B e) : ℝ) := by
      simpa only [← hB t] using hpick t (fun e _ => B e)

end

section

private theorem not_existsShift_of_listBlocks (D : ℕ × ℕ → List ℕ)
    (hne : ∀ z, D z ≠ []) (hp : ∀ z, ∀ a ∈ D z, 0 < a)
    (h0 : Summable fun z => ((D z).map (fun a : ℕ => (1 : ℝ) / ((a : ℝ) + 0))).sum)
    (hq : ∀ t : ℕ, 1 ≤ t → ∃ q : ℚ,
      (∑' z, ((D z).map (fun a : ℕ => (1 : ℝ) / ((a : ℝ) + (t : ℝ)))).sum) = (q : ℝ)) :
    ¬ existsShiftWithIrrationalReciprocalSum := by
  classical
  let Pos := (z : ℕ × ℕ) × Fin (D z).length
  let (z : ℕ × ℕ) : Nonempty (Fin (D z).length) := ⟨⟨0, List.length_pos_iff.mpr (hne z)⟩⟩
  let e : ℕ ≃ Pos := Classical.choice inferInstance
  let d (p : Pos) : ℕ := (D p.1)[p.2.val]
  let f (t : ℕ) (p : Pos) : ℝ := 1 / ((d p : ℝ) + t)
  have hd (p : Pos) : 0 < d p := hp _ _ (List.getElem_mem ..)
  have hrow (t : ℕ) (z : ℕ × ℕ) : (∑' i : Fin (D z).length, f t ⟨z, i⟩) =
      ((D z).map (fun a : ℕ => (1 : ℝ) / ((a : ℝ) + t))).sum := by
    rw [tsum_fintype]
    let g (a : ℕ) : ℝ := 1 / ((a : ℝ) + t)
    calc
      _ = (List.ofFn (g ∘ fun i : Fin (D z).length => (D z)[i.val])).sum :=
        (Fin.sum_ofFn _).symm
      _ = _ := by rw [← List.map_ofFn, List.ofFn_getElem]
  have hs0 : Summable (f 0) := by
    apply (summable_sigma_of_nonneg (f := f 0) (by intro p; dsimp [f]; positivity)).2
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [hrow, Nat.cast_zero] using h0
  have hs (t : ℕ) : Summable (f t) := by
    apply Summable.of_nonneg_of_le (fun p => by dsimp [f]; positivity) _ hs0
    intro p
    dsimp [f]
    simp only [Nat.cast_zero, add_zero]
    exact one_div_le_one_div_of_le (by exact_mod_cast hd p) (le_add_of_nonneg_right t.cast_nonneg)
  intro h
  obtain ⟨t, ht, hi⟩ := h (d ∘ e) (fun n => hd (e n)) (by
    simpa [f, Function.comp_def] using (e.summable_iff.mpr hs0))
  obtain ⟨q, hq'⟩ := hq t ht
  apply hi
  refine ⟨q, ?_⟩
  change (q : ℝ) = ∑' n, f t (e n)
  rw [e.tsum_eq, (hs t).tsum_sigma]
  simpa only [hrow] using hq'.symm


end


open Finset Filter

noncomputable section
-- Pairing subsets by toggling a fixed index cancels a row at the corresponding shift.
open Switch

private def pole {d : ℕ} (C : ℕ) (S : Finset (Fin d)) (t : ℕ) := C + b S + h S * t

private lemma pole_insert {d C t : ℕ} {S : Finset (Fin d)} {j : Fin d} (hj : j ∉ S) :
    pole C (insert j S) t + (j.val + 1) * e d j = pole C S t + t * e d j := by
  have hi := b_add_cost (insert j S)
  have hs := b_add_cost S
  simp only [cost, sum_insert hj] at hi hs
  simp only [pole, h, sum_insert hj, add_mul]; linarith [Nat.mul_comm t (e d j)]

private lemma pole_min {d C : ℕ} {S : Finset (Fin d)} (hS : S ≠ ∅) :
    pole (d := d) C ∅ (d + 1) < pole C S (d + 1) := by
  induction S using Finset.induction_on with
  | empty => contradiction
  | insert j S hj ih =>
    have he := pole_insert (C := C) (t := d + 1) hj
    have hlt : (j.val + 1) * e d j < (d + 1) * e d j :=
      Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ j.isLt) (e_pos j)
    by_cases hs : S = ∅
    · subst S; omega
    · exact (ih hs).trans (by omega)

private def sign {d : ℕ} (S : Finset (Fin d)) : ℝ := if Even S.card then 1 else -1

private def transform {d : ℕ} (M C k t : ℕ) : ℝ :=
  ∑ S : Finset (Fin d), sign S / ((M : ℝ) * k ^ 2 + pole C S t)

private lemma transform_zero {d : ℕ} (M C k : ℕ) (j : Fin d) :
    transform (d := d) M C k (j.val + 1) = 0 := by
  let f (S : Finset (Fin d)) := sign S / ((M : ℝ) * k ^ 2 + pole C S (j.val + 1))
  let U := (univ : Finset (Fin d)).erase j
  have hU : insert j U = univ := insert_erase (mem_univ _)
  have he := sum_powerset_insert (s := U) (a := j) (notMem_erase _ _) f
  rw [hU, powerset_univ, ← sum_add_distrib] at he
  apply he.trans
  apply sum_eq_zero
  intro S hS
  have hj : j ∉ S := notMem_mono (mem_powerset.mp hS) (notMem_erase _ _)
  have hp : pole C (insert j S) (j.val + 1) = pole C S (j.val + 1) := by
    have := pole_insert (C := C) (t := j.val + 1) hj; omega
  simp only [f, hp, sign, card_insert_of_notMem hj, Nat.even_add_one]
  split_ifs <;> simp_all [div_eq_mul_inv]

private def den {d : ℕ} (M C k : ℕ) (S : Finset (Fin d)) := (M * k ^ 2 + (C + b S)) / h S

private def block {d : ℕ} (M C k : ℕ) (side : Bool) : List ℕ :=
  (k ^ 2 + 1) :: (univ : Finset (Finset (Fin d))).toList.flatMap (fun S =>
    if decide (Even S.card) = side then List.replicate (M / h S) (den M C k S) else [])

private def value (D : List ℕ) (t : ℕ) : ℝ := (D.map (fun a : ℕ => (1 : ℝ) / ((a : ℝ) + t))).sum

private lemma sum_flatMap_map {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l <;> simp_all

private lemma block_value {d M C : ℕ} (hM : 0 < M) (hC : 0 < C)
    (hd : ∀ S : Finset (Fin d), h S ∣ M ∧ h S ∣ C + b S) (k t : ℕ) (s : Bool) :
    value (block (d := d) M C k s) t = 1 / ((k : ℝ) ^ 2 + 1 + t) +
      ∑ S : Finset (Fin d), if decide (Even S.card) = s then
        (M : ℝ) / ((M : ℝ) * k ^ 2 + pole C S t) else 0 := by
  classical
  simp only [value, block, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
    sum_flatMap_map, sum_map_toList]
  congr 1
  apply sum_congr rfl
  intro S _
  split_ifs with H
  · simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, den]
    have hdiv := dvd_add (dvd_mul_of_dvd_left (hd S).1 (k ^ 2)) (hd S).2
    have hne : (h S : ℝ) ≠ 0 := by exact_mod_cast (h_pos S).ne'
    rw [Nat.cast_div (hd S).1 hne, Nat.cast_div hdiv hne]
    simp only [pole, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    field_simp; ring
  · simp

private lemma block_diff {d M C : ℕ} (hM : 0 < M) (hC : 0 < C)
    (hd : ∀ S : Finset (Fin d), h S ∣ M ∧ h S ∣ C + b S) (k t : ℕ) :
    value (block (d := d) M C k true) t - value (block (d := d) M C k false) t =
      M * transform (d := d) M C k t := by
  rw [block_value hM hC hd, block_value hM hC hd, add_sub_add_left_eq_sub, ← sum_sub_distrib,
    transform, mul_sum]
  apply sum_congr rfl
  intro S _
  by_cases hi : Even S.card <;> simp [sign, hi, div_eq_mul_inv]

private lemma block_specs {d M C : ℕ} (hC : 0 < C)
    (hd : ∀ S : Finset (Fin d), h S ∣ M ∧ h S ∣ C + b S) (k : ℕ) (s : Bool) :
    block (d := d) M C k s ≠ [] ∧ ∀ a ∈ block (d := d) M C k s, 0 < a := by
  classical
  refine ⟨by simp [block], ?_⟩
  intro a ha
  simp only [block, List.mem_cons, List.mem_flatMap] at ha
  rcases ha with rfl | ⟨S, _, ha⟩
  · positivity
  split at ha
  · have h := List.eq_of_mem_replicate ha
    subst a
    have hdiv := dvd_add (dvd_mul_of_dvd_left (hd S).1 (k ^ 2)) (hd S).2
    exact Nat.div_pos (Nat.le_of_dvd (by positivity) hdiv) (h_pos S)
  · contradiction

private lemma value_nonneg (D : List ℕ) (t : ℕ) : 0 ≤ value D t := by
  induction D with
  | nil => exact le_rfl
  | cons a D ih => exact add_nonneg (by positivity : 0 ≤ (1:ℝ)/(a+t)) ih

private lemma value_le_zeroShift (D : List ℕ) (hD : ∀ a ∈ D, 0 < a) (t : ℕ) :
    value D t ≤ value D 0 := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    have ha : 0 < (a : ℝ) := by exact_mod_cast hD a (by simp)
    apply add_le_add _ (ih (fun x hx => hD x (by simp [hx])))
    simp only [Nat.cast_zero, add_zero]
    exact one_div_le_one_div_of_le ha (by simp : (a : ℝ) ≤ a + t)

private lemma block_quad {d M C : ℕ} (hM : 0 < M) (hC : 0 < C)
    (hd : ∀ S : Finset (Fin d), h S ∣ M ∧ h S ∣ C + b S) (s : Bool) (k : ℕ) (hk : 0 < k) :
    value (block (d := d) M C k s) 0 ≤ (1 + Fintype.card (Finset (Fin d)) : ℝ) / k ^ 2 := by
  rw [block_value hM hC hd]; simp only [Nat.cast_zero, add_zero]
  have hk' : 0 < (k : ℝ) ^ 2 := by positivity
  have hmain : ∀ S : Finset (Fin d),
      (M : ℝ) / ((M : ℝ) * k ^ 2 + pole C S 0) ≤ 1 / (k : ℝ) ^ 2 := by
    intro S
    apply (div_le_div_iff₀ (by positivity) hk').mpr
    simp
  calc
    _ ≤ 1 / (k : ℝ) ^ 2 + ∑ _S : Finset (Fin d), 1 / (k : ℝ) ^ 2 := by
      apply add_le_add (one_div_le_one_div_of_le hk' (by linarith)) (sum_le_sum ?_)
      intro S _
      split_ifs
      · exact hmain S
      · positivity
    _ = _ := by simp [div_eq_mul_inv]; ring

-- The two choices in a row differ at its own shift, with slowly varying differences.
private lemma exists_row (d : ℕ) : ∃ (D : ℕ → Bool → List ℕ) (K : ℕ),
    (∀ k s, D k s ≠ [] ∧ ∀ a ∈ D k s, 0 < a) ∧
    (∀ s, Summable fun k => value (D k s) 0) ∧
    (∀ k t, t < d → value (D k false) (t + 1) = value (D k true) (t + 1)) ∧
    ∀ k ≥ K, 0 < value (D k true) (d + 1) - value (D k false) (d + 1) ∧
      value (D k true) (d + 1) - value (D k false) (d + 1) ≤
      2 * (value (D (k + 1) true) (d + 1) - value (D (k + 1) false) (d + 1)) := by
  classical
  obtain ⟨M, C, hM, hC, hd⟩ := exists_parameters d
  obtain ⟨σ, hσ, hh⟩ := reciprocalSwitch_eventually (Finset (Fin d)) ∅ sign
    (fun S => (pole C S (d + 1) : ℝ)) (by simp [sign]) (fun _ => by positivity)
    (fun _ hS => by exact_mod_cast pole_min hS) M hM
  obtain ⟨K, hK⟩ := eventually_atTop.mp hh
  let D (k : ℕ) (s : Bool) := block (d := d) M C k (if σ = 1 then s else !s)
  refine ⟨D, K, fun k s => block_specs hC hd k _, ?_, ?_, ?_⟩
  · intro s; apply row_summable_of_quad _ (1 + Fintype.card (Finset (Fin d)))
    · exact fun _ => value_nonneg _ _
    · exact fun n hn => block_quad hM hC hd _ n hn
  · intro k t ht
    have hq := block_diff hM hC hd k (t + 1)
    rw [transform_zero M C k (⟨t, ht⟩ : Fin d)] at hq
    rw [mul_zero, sub_eq_zero] at hq
    by_cases h : σ = 1 <;> simp [D, h, hq]
  · have hdiff (k) : value (D k true) (d + 1) - value (D k false) (d + 1) =
        (M : ℝ) * (σ * transform (d := d) M C k (d + 1)) := by
      have hq := block_diff hM hC hd k (d + 1)
      rcases hσ with rfl | rfl <;> norm_num [D] <;> linarith
    intro k hk
    obtain ⟨hpos, hstep⟩ := hK k hk
    rw [hdiff, hdiff]
    refine ⟨mul_pos (by exact_mod_cast hM) hpos, ?_⟩
    calc _ ≤ (M : ℝ) * (2 * (σ * transform (d := d) M C (k + 1) (d + 1))) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
         _ = _ := by ring

-- Assemble the summable rows, then enumerate all denominators including repetitions.
private lemma rational_blocks : ∃ D : ℕ × ℕ → List ℕ,
    (∀ z, D z ≠ []) ∧ (∀ z, ∀ a ∈ D z, 0 < a) ∧ Summable (fun z => value (D z) 0) ∧
    ∀ t : ℕ, 1 ≤ t → ∃ q : ℚ, (∑' z, value (D z) t) = (q : ℝ) := by
  classical
  choose D K hD hs hfix hstep using exists_row
  let W (d k : ℕ) := value (D d k false) 0 + value (D d k true) 0
  have hW d k : 0 ≤ W d k := add_nonneg (value_nonneg ..) (value_nonneg ..)
  have hws d : Summable (W d) := (hs d false).add (hs d true)
  obtain ⟨N, hN, hsum⟩ := exists_summable_shift hW hws K
  let V (d k : ℕ) (s : Bool) (t : ℕ) := value (D d (k + N d) s) (t + 1)
  have hbound d k s : value (D d (k + N d) s) 0 ≤ W d (k + N d) := by
    cases s <;> dsimp [W] <;> linarith [value_nonneg (D d (k + N d) true) 0,
      value_nonneg (D d (k + N d) false) 0]
  have hdom d k s t : 0 ≤ V d k s t ∧ V d k s t ≤ W d (k + N d) :=
    ⟨value_nonneg .., (value_le_zeroShift _ (hD d _ s).2 _).trans (hbound ..)⟩
  have hrow d s : Summable (fun k => V d k s d) :=
    ((summable_nat_add_iff (N d)).2 (hws d)).of_nonneg_of_le
      (fun k => (hdom d k s d).1) (fun k => (hdom d k s d).2)
  obtain ⟨B, hB⟩ := exists_bool_rows_rational_tsum V (fun d k => W d (k + N d)) hsum hdom
    (fun d k t ht => hfix d _ t ht) (by
      intro d
      have hst k := hstep d (k + N d) ((hN d).trans (Nat.le_add_left ..))
      obtain ⟨hlt, hi⟩ := binaryChoice_covers_Icc (fun k => (hdom d k false d).1)
        (fun k => (hdom d k true d).1) (hrow ..) (hrow ..) (fun k => (hst k).1)
        (fun k => by simpa only [V, Nat.add_right_comm k 1 (N d)] using (hst k).2)
      refine ⟨_, _, hlt, fun y hy => ?_⟩
      obtain ⟨c, hc⟩ := hi y ⟨hy.1.le, hy.2.le⟩
      refine ⟨c, ?_⟩
      refine (tsum_congr fun k ↦ ?_).trans hc.tsum_eq
      cases c k <;> rfl)
  refine ⟨fun z => D z.1 (z.2 + N z.1) (B z.1 z.2), fun z => (hD ..).1,
    fun z => (hD ..).2, hsum.of_nonneg_of_le (fun _ => value_nonneg ..) (fun _ => hbound ..), ?_⟩
  rintro (_ | t) ht
  · omega
  · exact hB t

/--
Resolved false: Kovač and Tao constructed a strictly increasing sequence of positive integers `a_k`
with `∑ 1/a_k < ∞` such that every well-defined `∑ 1/(a_k + t)` with `t ∈ ℤ` is rational, so no `t ≥
1` gives an irrational sum. erdosproblems.com/266 lists the problem as disproved.

Source: T. F.
Bloom, Erdős Problems, Problem #266, https://www.erdosproblems.com/266 (status DISPROVED (LEAN));
resolution: V. Kovač and T. Tao, On several irrationality problems for Ahmes series,
arXiv:2406.17593 (2024), abstract: there is a sequence (a_k) such that all well-defined sums ∑
1/(a_k + t), t ∈ ℤ, are rational; erdosproblems.com/266: the sequence is strictly increasing,
https://arxiv.org/abs/2406.17593.
-/
public theorem existsShiftWithIrrationalReciprocalSum_refuted :
    ¬ existsShiftWithIrrationalReciprocalSum := by
  obtain ⟨D, hne, hp, hs, hq⟩ := rational_blocks
  exact not_existsShift_of_listBlocks D hne hp (by simpa only [value, Nat.cast_zero] using hs) hq

end
end MathlibExt.NumberTheory.ShiftedReciprocalSumIrrationalErdosProblem266Wanted
