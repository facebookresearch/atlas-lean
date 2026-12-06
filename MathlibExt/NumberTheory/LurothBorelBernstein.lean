/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LurothConvergent
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borel–Bernstein theorem for Lüroth digits

The measure of the set of points whose digits meet or exceed a sequence of positive thresholds
infinitely often is determined by summability of the reciprocal thresholds. For a real-valued
function of any fixed number of consecutive digits and arbitrary real thresholds, summability
of the discrete block probabilities likewise determines whether the measure is zero or one.

## References

* Dmitry Kleinbock and Yuqing Zhang, *Metrical Properties of Functions of Consecutive Digits in
  Lüroth Series*, INTEGERS 24 (2024), Article A67, Theorems 1 and 3 (pp. 2–3, 6–7),
  with the discrete sum $H$ from (4). Their Theorem 3 uses the cylinder Borel–Cantelli lemma
  quoted as Theorem 5.
* Adam Brown-Sarre, Gerardo González Robert, and Mumtaz Hussain, *Metrical properties of
  weighted products of consecutive Lüroth digits*, arXiv:2306.06886, Lemma 3.2 (quoted as
  Kleinbock and Zhang's Theorem 5). Their argument uses pairwise factorization for separated
  blocks. The Lean proof instead chooses a divergent residue class of mutually independent
  blocks and applies the second Borel–Cantelli lemma.
* H. Jager and C. de Vroedt, *Lüroth series and their ergodic properties*, Indagationes
  Mathematicae 31 (1969), pp. 31–42 (the digit law and the source of Theorem 1).
* ATLAS, `MathlibExt.NumberTheory.LurothConsecutiveDigitsIntegral`: the finite-block laws
  and the divergent residue-class argument are factored out of the proof of
  `volume_lurothConsecutiveDigits_zero_one_integral` for reuse here.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Function

namespace MetaMathlibExt
namespace volume_lurothDigit_ge_zero_one

private abbrev unitInterval := Ioc (0 : ℝ) 1
private noncomputable abbrev μ : Measure ℝ := volume.restrict unitInterval

private theorem prob_univ : μ univ = 1 := by
  simp [μ, unitInterval]

private theorem measurable_digit : Measurable lurothDigit := by
  unfold lurothDigit
  fun_prop

private theorem measurable_map : Measurable lurothMap := by
  unfold lurothMap
  have hd : Measurable fun x => (lurothDigit x : ℝ) :=
    (measurable_of_countable ((↑) : ℕ → ℝ)).comp measurable_digit
  fun_prop

private theorem measurable_seq (n : ℕ) : Measurable fun x => lurothDigitSeq x n :=
  measurable_digit.comp (measurable_map.iterate n)

-- The branch with digit n + 2 is mapped affinely onto the entire unit interval.
private def slope (n : ℕ) : ℝ := (n + 2) * (n + 1)

private def affine (n : ℕ) (x : ℝ) : ℝ := slope n * x - (n + 1)

private theorem branch_iff (n : ℕ) (x : ℝ) :
    affine n x ∈ unitInterval ↔ x ∈ unitInterval ∧ lurothDigit x = n + 2 := by
  let q : ℝ := n + 1
  have hq : 1 ≤ q := by simp [q]
  have hpos : 0 < q := by linarith
  have hsucc : 0 < q + 1 := by positivity
  have hlo : 0 < affine n x ↔ 1 < (q + 1) * x := by
    have : affine n x = q * ((q + 1) * x - 1) := by unfold affine slope q; ring
    rw [this, mul_pos_iff_of_pos_left hpos, sub_pos]
  have hhi : affine n x ≤ 1 ↔ q * x ≤ 1 := by
    have : affine n x - 1 = (q + 1) * (q * x - 1) := by unfold affine slope q; ring
    rw [← sub_nonpos, this, ← mul_zero (q + 1), mul_le_mul_iff_right₀ hsucc, sub_nonpos]
  rw [Set.mem_Ioc, hlo, hhi]
  have hd (hx : 0 < x) : lurothDigit x = n + 2 ↔ q * x ≤ 1 ∧ 1 < (q + 1) * x := by
    simp only [lurothDigit, Nat.succ.injEq, Nat.floor_eq_iff (by positivity : 0 ≤ 1 / x),
      Nat.cast_add, Nat.cast_one, le_div_iff₀ hx, div_lt_iff₀ hx, q]
  constructor
  · rintro ⟨hl, hu⟩
    have hx : 0 < x := pos_of_mul_pos_right (by linarith : 0 < (q + 1) * x) hsucc.le
    exact ⟨⟨hx, le_trans (le_mul_of_one_le_left hx.le hq) hu⟩, (hd hx).2 ⟨hu, hl⟩⟩
  · rintro ⟨hx, h⟩
    exact ((hd hx.1).1 h).symm

private theorem affine_eq_map {n : ℕ} {x : ℝ} (h : lurothDigit x = n + 2) :
    affine n x = lurothMap x := by
  simp [affine, slope, lurothMap, h]
  ring

private theorem volume_affine (n : ℕ) (t : Set ℝ) :
    volume (affine n ⁻¹' t) = ENNReal.ofReal (slope n)⁻¹ * volume t := by
  have hp : 0 < slope n := by unfold slope; positivity
  change volume ((slope n * ·) ⁻¹' ((· + -((n : ℝ) + 1)) ⁻¹' t)) = _
  rw [Real.volume_preimage_mul_left hp.ne', abs_of_pos (inv_pos.mpr hp),
    measure_preimage_add_right]

-- Disintegrate over the first digit. The distribution of the remaining orbit on each
-- branch is a constant multiple of the same restricted Lebesgue measure.
private theorem branch_sum (D : Set ℕ) (t : Set ℝ) (ht : MeasurableSet t) :
    μ (lurothDigit ⁻¹' D ∩ lurothMap ⁻¹' t) =
      (∑' n : {n : ℕ // n + 2 ∈ D}, ENNReal.ofReal (slope n)⁻¹) * μ t := by
  let B (n : {n : ℕ // n + 2 ∈ D}) := affine n ⁻¹' (t ∩ unitInterval)
  have hB (n) (x : ℝ) : x ∈ B n ↔
      x ∈ unitInterval ∧ lurothDigit x = n.val + 2 ∧ lurothMap x ∈ t := by
    change (affine n x ∈ t ∧ affine n x ∈ unitInterval) ↔ _
    rw [branch_iff]
    constructor
    · rintro ⟨htx, hx, hd⟩
      exact ⟨hx, hd, affine_eq_map hd ▸ htx⟩
    · rintro ⟨hx, hd, htx⟩
      exact ⟨affine_eq_map hd ▸ htx, hx, hd⟩
  have hdisj : Pairwise (Disjoint on B) := by
    intro i j hij
    apply disjoint_left.2
    intro x hi hj
    have hi_eq := ((hB i x).1 hi).2.1
    have hj_eq := ((hB j x).1 hj).2.1
    exact hij (Subtype.ext (Nat.add_right_cancel (hi_eq.symm.trans hj_eq)))
  have hm (n) : MeasurableSet (B n) := by
    apply (ht.inter measurableSet_Ioc).preimage
    unfold affine
    fun_prop
  rw [Measure.restrict_apply' measurableSet_Ioc]
  have heq : (lurothDigit ⁻¹' D ∩ lurothMap ⁻¹' t) ∩ unitInterval = ⋃ n, B n := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, hB]
    constructor
    · rintro ⟨⟨hd, htx⟩, hx⟩
      have h : 1 ≤ ⌊1 / x⌋₊ :=
        (Nat.one_le_floor_iff _).2 ((le_div_iff₀ hx.1).2 (by simpa using hx.2))
      have he : lurothDigit x = (lurothDigit x - 2) + 2 := by unfold lurothDigit; omega
      exact ⟨⟨_, he ▸ hd⟩, hx, he, htx⟩
    · rintro ⟨n, hx, hd, htx⟩
      exact ⟨⟨hd ▸ n.property, htx⟩, hx⟩
  rw [heq, measure_iUnion hdisj hm, ← ENNReal.tsum_mul_right]
  congr 1
  funext n
  exact (volume_affine n _).trans (by rw [Measure.restrict_apply' measurableSet_Ioc])

private theorem first_tail (D : Set ℕ) (t : Set ℝ) (ht : MeasurableSet t) :
    μ (lurothDigit ⁻¹' D ∩ lurothMap ⁻¹' t) = μ (lurothDigit ⁻¹' D) * μ t := by
  have h := branch_sum D univ MeasurableSet.univ
  simp only [preimage_univ, inter_univ, prob_univ, mul_one] at h
  rw [branch_sum D t ht, h]

private noncomputable def block (D : ℕ → Set ℕ) (n : ℕ) : Set ℝ :=
  ⋂ i ∈ Finset.range n, (fun x => lurothDigitSeq x i) ⁻¹' D i

private theorem block_measure (D : ℕ → Set ℕ) (n : ℕ) :
    μ (block D n) = ∏ i ∈ Finset.range n, μ (lurothDigit ⁻¹' D i) := by
  induction n generalizing D with
  | zero => simp [block]
  | succ n ih =>
    let tail := block (fun i => D (i + 1)) n
    have htail : MeasurableSet tail :=
      .iInter fun i => .iInter fun _ => (measurable_seq i) (.of_discrete)
    have heq : block D (n + 1) = lurothDigit ⁻¹' D 0 ∩ lurothMap ⁻¹' tail := by
      ext x
      simp only [block, tail, mem_inter_iff, mem_preimage, mem_iInter, Finset.mem_range]
      constructor
      · intro h
        exact ⟨h 0 (by omega), fun i hi => by
          simpa [lurothDigitSeq, Function.iterate_succ_apply] using h (i + 1) (by omega)⟩
      · rintro ⟨h, ht⟩ (_ | i) hi
        · exact h
        · simpa [lurothDigitSeq, Function.iterate_succ_apply] using ht i (by omega)
    rw [heq, first_tail _ _ htail, Finset.prod_range_succ', mul_comm]
    exact congrArg (· * _) (ih _)

-- Fill gaps in a finite selection of digits with unrestricted digit sets.
private theorem finite_law (D : ℕ → Set ℕ) (s : Finset ℕ) :
    μ (⋂ i ∈ s, (fun x => lurothDigitSeq x i) ⁻¹' D i) =
      ∏ i ∈ s, μ (lurothDigit ⁻¹' D i) := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  let A (i : ℕ) : Set ℕ := if i ∈ s then D i else univ
  have hblock : (⋂ i ∈ s, (fun x => lurothDigitSeq x i) ⁻¹' D i) = block A n := by
    ext x
    simp only [block, mem_iInter, mem_preimage]
    constructor
    · intro h i _
      by_cases hi : i ∈ s <;> simp [A, hi, h]
    · intro h i hi
      simpa [A, hi] using h i (hn hi)
  rw [hblock, block_measure]
  have hw (i : ℕ) :
      μ (lurothDigit ⁻¹' A i) = if i ∈ s then μ (lurothDigit ⁻¹' D i) else 1 := by
    by_cases hi : i ∈ s <;> simp [A, hi]
  simp only [hw, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hn]

private theorem marginal (D : ℕ → Set ℕ) (i : ℕ) :
    μ ((fun x => lurothDigitSeq x i) ⁻¹' D i) = μ (lurothDigit ⁻¹' D i) := by
  simpa using finite_law D {i}

private theorem indep (D : ℕ → Set ℕ) :
    iIndepSet (fun i => (fun x => lurothDigitSeq x i) ⁻¹' D i) μ := by
  apply (iIndepSet_iff_meas_biInter (fun i => (measurable_seq i) (.of_discrete))).2
  intro s
  simpa only [marginal D] using finite_law D s

-- On (0,1] the first digit lies between 1/x and 2/x.
private theorem tail_bounds (y : ℝ) (hy : 0 < y) :
    ENNReal.ofReal (min 1 y⁻¹) ≤ μ {x | y ≤ (lurothDigit x : ℝ)} ∧
      μ {x | y ≤ (lurothDigit x : ℝ)} ≤ ENNReal.ofReal (2 * y⁻¹) := by
  rw [Measure.restrict_apply' measurableSet_Ioc]
  constructor
  · calc
      ENNReal.ofReal (min 1 y⁻¹) = volume (Ioc (0 : ℝ) (min 1 y⁻¹)) := by simp
      _ ≤ _ := by
        apply measure_mono
        rintro x ⟨hx, hu⟩
        have hxy := (le_min_iff.mp hu).2
        have h : y ≤ 1 / x := (le_div_iff₀ hx).2 (by
          rw [inv_eq_one_div, le_div_iff₀ hy] at hxy
          exact (mul_comm y x).trans_le hxy)
        have hd := Nat.lt_floor_add_one (1 / x)
        exact ⟨h.trans (by simpa [lurothDigit] using hd.le), hx, (le_min_iff.mp hu).1⟩
  · calc
      _ ≤ volume (Ioc (0 : ℝ) (2 * y⁻¹)) := by
        apply measure_mono
        rintro x ⟨hd, hx, hu⟩
        have hf := Nat.floor_le (by positivity : 0 ≤ 1 / x)
        have hfloor := (le_div_iff₀ hx).1 hf
        have he : y ≤ (⌊1 / x⌋₊ : ℝ) + 1 := by simpa [lurothDigit] using hd
        have hmul := mul_le_mul_of_nonneg_right he hx.le
        exact ⟨hx, (le_div_iff₀ hy).2 (by nlinarith)⟩
      _ = _ := by simp

end volume_lurothDigit_ge_zero_one

open volume_lurothDigit_ge_zero_one

namespace volume_lurothConsecutiveDigits_zero_one_integral

private theorem indepFun : iIndepFun (fun i x => lurothDigitSeq x i) μ := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
  intro s D _
  simpa only [marginal D] using finite_law D s

private theorem first_digit_mass (d : ℕ) :
    μ (lurothDigit ⁻¹' {d}) =
      if 2 ≤ d then ENNReal.ofReal (1 / ((d : ℝ) * ((d : ℝ) - 1))) else 0 := by
  have h := branch_sum {d} univ MeasurableSet.univ
  simp only [preimage_univ, inter_univ, prob_univ, mul_one] at h
  rw [h]
  by_cases hd : 2 ≤ d
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    let ins : Unique {j : ℕ // j + 2 ∈ ({n + 2} : Set ℕ)} :=
      ⟨⟨⟨n, rfl⟩⟩, fun j => Subtype.ext (Nat.add_right_cancel j.property)⟩
    have hdefault : (default : {j : ℕ // j + 2 ∈ ({n + 2} : Set ℕ)}).val = n := rfl
    have hs : (↑n + 2 : ℝ) - 1 = ↑n + 1 := by ring
    simp [hdefault, slope, hs, one_div]
  · have : IsEmpty {j : ℕ // j + 2 ∈ ({d} : Set ℕ)} :=
      ⟨fun j => hd (show 2 ≤ d from j.property ▸ Nat.le_add_left 2 j.val)⟩
    simp [hd]

/-- **Joint distribution of Lüroth digits.** Under Lebesgue measure on $(0,1]$, the digit
sequence is distributed as a product of identical discrete measures, each giving mass
$1/(d(d-1))$ to digit $d \ge 2$ and zero mass to digits $0$ and $1$.

Source: ATLAS, *Measure of Lüroth cylinders*. The finite cylinder probabilities determine the
joint distribution. -/
public theorem measurePreserving_digitSeq :
    ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧
      (∀ d : ℕ, ν {d} = if 2 ≤ d then ENNReal.ofReal (1 / ((d : ℝ) * ((d : ℝ) - 1))) else 0) ∧
      MeasurePreserving lurothDigitSeq (volume.restrict (Ioc (0 : ℝ) 1))
        (Measure.infinitePi fun _ : ℕ => ν) := by
  have : IsProbabilityMeasure μ := ⟨prob_univ⟩
  refine ⟨μ.map lurothDigit,
    (Measure.isProbabilityMeasure_map_iff measurable_digit.aemeasurable).2 ‹_›,
    fun d => ?_, measurable_pi_iff.2 measurable_seq, ?_⟩
  · rw [Measure.map_apply measurable_digit (measurableSet_singleton d), first_digit_mass]
  · rw [show lurothDigitSeq = (fun x i => lurothDigitSeq x i) from rfl,
      indepFun.map_fun_eq_infinitePi_map measurable_seq]
    congr 1
    funext i
    ext s hs
    rw [Measure.map_apply (measurable_seq i) hs, Measure.map_apply measurable_digit hs,
      marginal (fun _ => s)]

end volume_lurothConsecutiveDigits_zero_one_integral

/-- **Borel–Bernstein theorem for Lüroth digits.** Let $(\Psi(n))_{n \ge 0}$ be a sequence of
positive reals, write $d_k(x)$ for the $k$-th Lüroth digit of $x$, and let $E$ be the set of
$x \in (0, 1]$ such that $d_{n+1}(x) \ge \Psi(n)$ for infinitely many $n$. If
$\sum_{n \ge 0} 1 / \Psi(n) < \infty$ then $E$ has Lebesgue measure $0$, and if
$\sum_{n \ge 0} 1 / \Psi(n) = \infty$ then $E$ has Lebesgue measure $1$.

The paper quotes this result from Jager and de Vroedt (its reference [3]).

Source: Dmitry Kleinbock and Yuqing Zhang, *Metrical Properties of Functions of
Consecutive Digits in Lüroth Series*, INTEGERS 24 (2024), Article A67, Theorem 1
(`integers-2024-A67-thm-1`). -/
public theorem volume_lurothDigit_ge_zero_one (Ψ : ℕ → ℝ) (hΨ : ∀ n, 0 < Ψ n) :
    let E := {x ∈ Set.Ioc (0 : ℝ) 1 | ∃ᶠ n in atTop, Ψ n ≤ lurothDigitSeq x n}
    (Summable (fun n => (Ψ n)⁻¹) → volume E = 0) ∧
      (¬ Summable (fun n => (Ψ n)⁻¹) → volume E = 1) := by
  let D (n : ℕ) : Set ℕ := {d | Ψ n ≤ (d : ℝ)}
  let A (n : ℕ) := (fun x => lurothDigitSeq x n) ⁻¹' D n
  have hA (n) : MeasurableSet (A n) := (measurable_seq n) .of_discrete
  have hE : volume {x ∈ Set.Ioc (0 : ℝ) 1 | ∃ᶠ n in atTop, Ψ n ≤ lurothDigitSeq x n} =
      μ (limsup A atTop) := by
    rw [Measure.restrict_apply' measurableSet_Ioc]
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_limsup_iff_frequently_mem, A, D, mem_preimage]
    exact and_comm
  dsimp only
  rw [hE]
  have hb (n) : ENNReal.ofReal (min 1 (Ψ n)⁻¹) ≤ μ (A n) ∧
      μ (A n) ≤ ENNReal.ofReal (2 * (Ψ n)⁻¹) := by
    dsimp only [A]
    rw [marginal D]
    exact tail_bounds _ (hΨ n)
  constructor
  · intro h
    apply measure_limsup_atTop_eq_zero
    exact ne_top_of_le_ne_top (h.mul_left 2).tsum_ofReal_ne_top
      (tsum_le_tsum fun n => (hb n).2)
  · intro h
    apply measure_limsup_eq_one hA (indep D)
    by_contra hfinite
    have hmin : Summable fun n => min 1 (Ψ n)⁻¹ := by
      refine .of_nonneg_of_le (fun n => le_min zero_le_one (inv_nonneg.2 (hΨ n).le)) (fun n => ?_)
        (ENNReal.summable_toReal hfinite)
      exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_tsum_ne_top hfinite n)).1 (hb n).1
    apply h (hmin.congr_atTop ?_)
    filter_upwards [hmin.tendsto_atTop_zero.eventually_lt_const zero_lt_one] with n hn
    change min 1 (Ψ n)⁻¹ < 1 at hn
    exact min_eq_right ((min_lt_iff.mp hn).resolve_left (lt_irrefl _)).le

private noncomputable def lurothDigitBlock {m : ℕ} (n : ℕ) (x : ℝ) (i : Fin m) : ℕ :=
  lurothDigitSeq x (n + i)

private theorem measurable_block {m : ℕ} {ν : Measure ℕ}
    (h : MeasurePreserving lurothDigitSeq μ (Measure.infinitePi fun _ : ℕ => ν)) (n : ℕ) :
    Measurable (lurothDigitBlock (m := m) n) :=
  (measurable_pi_iff.2 fun i : Fin m => measurable_pi_apply (n + (i : ℕ))).comp h.measurable

private theorem map_blocks {m : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h : MeasurePreserving lurothDigitSeq μ (Measure.infinitePi fun _ : ℕ => ν)) (r : ℕ) :
    μ.map (fun x k => lurothDigitBlock (m := m) (r + k * (m + 1)) x) =
      Measure.infinitePi (fun _ : ℕ => Measure.pi fun _ : Fin m => ν) := by
  let f (p : ℕ × Fin m) := r + (p.1 * (m + 1) + p.2)
  have hf : Function.Injective f := by
    intro p q hpq
    have hpair : (p.1, p.2.castSucc) = (q.1, q.2.castSucc) :=
      (Nat.divModEquiv (m + 1)).symm.injective (Nat.add_left_cancel hpq)
    exact Prod.ext (congrArg (Prod.fst : ℕ × Fin (m + 1) → ℕ) hpair)
      (Fin.ext (congrArg (fun u : ℕ × Fin (m + 1) => (u.2 : ℕ)) hpair))
  let project (d : ℕ → ℕ) (p : ℕ × Fin m) := d (f p)
  let curry := MeasurableEquiv.curry ℕ (Fin m) ℕ
  have hproject : Measurable project := measurable_pi_iff.2 fun i => measurable_pi_apply (f i)
  have hcomp : (fun x k => lurothDigitBlock (m := m) (r + k * (m + 1)) x) =
      curry ∘ project ∘ lurothDigitSeq := by
    ext x k i
    simp [curry, project, f, lurothDigitBlock, Nat.add_assoc]
  rw [hcomp, ← Measure.map_map curry.measurable (hproject.comp h.measurable),
    ← Measure.map_map hproject h.measurable, h.map_eq,
    Measure.map_infinitePi_infinitePi_of_inj (f := f) hf]
  rw [show curry = MeasurableEquiv.curry ℕ (Fin m) ℕ from rfl,
    Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin m) => ν)]
  simp only [Measure.infinitePi_eq_pi]

private theorem map_block {m : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h : MeasurePreserving lurothDigitSeq μ (Measure.infinitePi fun _ : ℕ => ν)) (r : ℕ) :
    μ.map (lurothDigitBlock (m := m) r) = Measure.pi fun _ : Fin m => ν := by
  have he : lurothDigitBlock (m := m) r =
      (fun d : ℕ → Fin m → ℕ => d 0) ∘ (fun x k => lurothDigitBlock (r + k * (m + 1)) x) := by
    simp [Function.comp_def]
  rw [he, ← Measure.map_map (measurable_pi_apply 0)
    (measurable_pi_iff.2 fun k => measurable_block h (r + k * (m + 1))), map_blocks h,
    Measure.infinitePi_map_eval]

/-- **Law of a finite block of Lüroth digits.** If the entire digit sequence on $(0,1]$ has
product law with common probability measure $ν$ on $ℕ$, then the $m$ consecutive digits
starting at any index $n$ have the $m$-fold product law of $ν$. -/
public theorem measurePreserving_lurothDigitBlock {m : ℕ} {ν : Measure ℕ}
    [IsProbabilityMeasure ν]
    (h : MeasurePreserving lurothDigitSeq (volume.restrict (Ioc (0 : ℝ) 1))
      (Measure.infinitePi fun _ : ℕ => ν)) (n : ℕ) :
    MeasurePreserving (fun (x : ℝ) (i : Fin m) => lurothDigitSeq x (n + i))
      (volume.restrict (Ioc (0 : ℝ) 1)) (Measure.pi fun _ : Fin m => ν) :=
  ⟨measurable_block h n, map_block h n⟩

/-- **Measure of a set of digit tuples.** For a probability measure $ν$ on $ℕ$ assigning
mass $1/(d(d-1))$ to each $d \ge 2$ and zero elsewhere, its finite product assigns to a set
of tuples the sum of the products of their digit masses, restricted to digits at least two. -/
public theorem lurothDigitPi_apply {m : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ∀ d : ℕ, ν {d} = if 2 ≤ d then ENNReal.ofReal (1 / ((d : ℝ) * ((d : ℝ) - 1))) else 0)
    (S : Set (Fin m → ℕ)) :
    (Measure.pi fun _ : Fin m => ν) S =
      ∑' d : {d : Fin m → ℕ | (∀ i, 2 ≤ d i) ∧ d ∈ S},
        ∏ i, ENNReal.ofReal (1 / ((d.val i : ℝ) * ((d.val i : ℝ) - 1))) := by
  classical
  let D := {d : Fin m → ℕ | (∀ i, 2 ≤ d i) ∧ d ∈ S}
  rw [← Measure.tsum_indicator_apply_singleton _ _ .of_discrete,
    tsum_subtype (D) (fun d => ∏ i, ENNReal.ofReal (1 / ((d i : ℝ) * ((d i : ℝ) - 1))))]
  apply tsum_congr
  intro d
  by_cases hy : d ∈ S
  · by_cases hd : ∀ i, 2 ≤ d i
    · simp [D, hy, hd, Measure.pi_singleton, hν]
    · obtain ⟨i, hi⟩ := not_forall.mp hd
      have hz : ∏ j, ν {d j} = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hν, hi])
      simp [D, hy, hd, hz]
  · simp [D, hy]

/-- **Second Borel–Cantelli for Lüroth digit blocks.** Suppose the digit sequence on $(0,1]$
has product law with common probability measure $ν$ on $ℕ$. If the sum of the measures of the
length-$m$ block events starting at index $n$ with allowed tuples $S_n$ is infinite, the set on
which these events occur infinitely often has full measure. A divergent residue class gives
independent events because its blocks are disjoint. -/
public theorem measure_limsup_lurothDigitBlock_eq_one {m : ℕ} {ν : Measure ℕ}
    [IsProbabilityMeasure ν]
    (h : MeasurePreserving lurothDigitSeq (volume.restrict (Ioc (0 : ℝ) 1))
      (Measure.infinitePi fun _ : ℕ => ν)) (S : ℕ → Set (Fin m → ℕ))
    (hdiv : ∑' n, (volume.restrict (Ioc (0 : ℝ) 1))
      ((fun (x : ℝ) (i : Fin m) => lurothDigitSeq x (n + i)) ⁻¹' S n) = ∞) :
    (volume.restrict (Ioc (0 : ℝ) 1))
      (limsup (fun n => (fun (x : ℝ) (i : Fin m) => lurothDigitSeq x (n + i)) ⁻¹' S n) atTop)
        = 1 := by
  have : IsProbabilityMeasure μ := ⟨prob_univ⟩
  let A (n : ℕ) := lurothDigitBlock n ⁻¹' S n
  change μ (limsup A atTop) = 1
  have hsum : (∑' n, μ (A n)) =
      ∑ r : Fin (m + 1), ∑' k : ℕ, μ (A (r + k * (m + 1))) := by
    rw [← (Nat.divModEquiv (m + 1)).symm.tsum_eq (fun n => μ (A n)), tsum_prod',
      tsum_comm, tsum_fintype]
    simp only [Nat.divModEquiv_symm_apply, Nat.add_comm]
  obtain ⟨r, hr⟩ : ∃ r : Fin (m + 1), (∑' k : ℕ, μ (A (r + k * (m + 1)))) = ∞ := by
    have ht : (∑ r : Fin (m + 1), ∑' k : ℕ, μ (A (r + k * (m + 1)))) = ∞ :=
      hsum.symm.trans hdiv
    simpa only [ENNReal.sum_eq_top, Finset.mem_univ, true_and] using ht
  let index (k : ℕ) : ℕ := r + k * (m + 1)
  have h_indep : iIndepFun (fun k => lurothDigitBlock (m := m) (index k)) μ := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun k => measurable_block h (index k))).2
    rw [show (fun x k => lurothDigitBlock (m := m) (index k) x) =
        (fun x k => lurothDigitBlock (r + k * (m + 1)) x) from rfl, map_blocks h]
    simp_rw [map_block h]
  have h_meas (k : ℕ) : MeasurableSet (A (index k)) :=
    measurable_block h (index k) .of_discrete
  have h_indepSet : iIndepSet (A ∘ index) μ := by
    apply (iIndepSet_iff_meas_biInter h_meas).2
    intro s
    exact h_indep.measure_inter_preimage_eq_mul s (sets := S ∘ index) fun _ _ => .of_discrete
  have hfull := measure_limsup_eq_one h_meas h_indepSet hr
  have hsub : limsup (A ∘ index) atTop ⊆ limsup A atTop := by
    intro x
    simp only [mem_limsup_iff_frequently_mem, frequently_atTop, Function.comp_apply]
    intro hx n
    obtain ⟨k, hk, hxk⟩ := hx n
    have hk' : k ≤ k * (m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos m)
    exact ⟨index k, by dsimp [index]; omega, hxk⟩
  have hle : μ (limsup A atTop) ≤ μ univ := measure_mono (subset_univ _)
  exact le_antisymm (by simpa only [measure_univ] using hle) (hfull ▸ measure_mono hsub)

/-- **Zero-one law for functions of consecutive Lüroth digits.** Let $m \in \mathbb{N}$, let $F$
be a real-valued function on $m$-tuples of natural numbers and let $(\Psi(n))_{n \ge 0}$ be a
real sequence. For $y \in \mathbb{R}$ put
$$H(y) = \sum_{a} \prod_{i=1}^{m} \frac{1}{a_i (a_i - 1)} \in [0, \infty],$$
the sum running over the $a = (a_1, \dots, a_m) \in \mathbb{N}^m$ with every $a_i \ge 2$ and
$F(a) \ge y$. Write $d_k(x)$ for the $k$-th Lüroth digit of $x$ and let $E$ be the set of
$x \in (0, 1]$ such that $F(d_{n+1}(x), \dots, d_{n+m}(x)) \ge \Psi(n)$ for infinitely many
$n$. If $\sum_{n \ge 0} H(\Psi(n)) < \infty$ then $E$ has Lebesgue measure $0$, and if
$\sum_{n \ge 0} H(\Psi(n)) = \infty$ then $E$ has Lebesgue measure $1$.

Unlike the paper, $F$ and $\Psi$ need not be positive.

Source: Dmitry Kleinbock and Yuqing Zhang, *Metrical Properties of Functions of
Consecutive Digits in Lüroth Series*, INTEGERS 24 (2024), Article A67, Theorem 3, with
`H` from (4) (`integers-2024-A67-thm-3`). -/
public theorem volume_lurothConsecutiveDigits_zero_one {m : ℕ}
    (F : (Fin m → ℕ) → ℝ) (Ψ : ℕ → ℝ) :
    let H : ℝ → ℝ≥0∞ := fun y => ∑' d : Fin m → ℕ,
      if (∀ i, 2 ≤ d i) ∧ y ≤ F d then ∏ i, ENNReal.ofReal (1 / ((d i : ℝ) * ((d i : ℝ) - 1)))
      else 0
    let E := {x ∈ Set.Ioc (0 : ℝ) 1 |
      ∃ᶠ n in atTop, Ψ n ≤ F (fun i => lurothDigitSeq x (n + i))}
    (∑' n, H (Ψ n) < ∞ → volume E = 0) ∧ (∑' n, H (Ψ n) = ∞ → volume E = 1) := by
  classical
  obtain ⟨ν, hprob, hν, hseq⟩ :=
    volume_lurothConsecutiveDigits_zero_one_integral.measurePreserving_digitSeq
  let S (n : ℕ) : Set (Fin m → ℕ) := {d | Ψ n ≤ F d}
  let A (n : ℕ) := lurothDigitBlock n ⁻¹' S n
  have hmass (n : ℕ) : μ (A n) = ∑' d : Fin m → ℕ,
      if (∀ i, 2 ≤ d i) ∧ Ψ n ≤ F d then
        ∏ i, ENNReal.ofReal (1 / ((d i : ℝ) * ((d i : ℝ) - 1))) else 0 := by
    calc
      _ = (Measure.pi fun _ : Fin m => ν) (S n) :=
        (measurePreserving_lurothDigitBlock hseq n).measure_preimage
          (MeasurableSet.of_discrete : MeasurableSet (S n)).nullMeasurableSet
      _ = _ := by
        rw [lurothDigitPi_apply hν]
        simpa only [Set.indicator_apply, mem_ofPred_eq, S] using
          (tsum_subtype {d : Fin m → ℕ | (∀ i, 2 ≤ d i) ∧ d ∈ S n}
            fun d => ∏ i, ENNReal.ofReal (1 / ((d i : ℝ) * ((d i : ℝ) - 1))))
  have hE : volume {x ∈ Ioc (0 : ℝ) 1 |
      ∃ᶠ n in atTop, Ψ n ≤ F (fun i => lurothDigitSeq x (n + i))} = μ (limsup A atTop) := by
    rw [Measure.restrict_apply' measurableSet_Ioc]
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_limsup_iff_frequently_mem, A, S, mem_preimage]
    exact and_comm
  dsimp only
  rw [hE, ← funext hmass]
  constructor
  · exact fun hc => measure_limsup_atTop_eq_zero hc.ne
  · exact measure_limsup_lurothDigitBlock_eq_one hseq S

end MetaMathlibExt
