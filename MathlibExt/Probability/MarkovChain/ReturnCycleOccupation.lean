/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteMarkovChainConstruction
public import Mathlib.Probability.Process.HittingTime
import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Probability.ErgodicMarkovChain
import MathlibExt.Probability.MarkovChain.AbelResolvent
import MathlibExt.Probability.Statistics.WaldInequalities
import Mathlib.Tactic.Linarith

/-!
# Stationary law from the occupations of a return cycle

At each time, keep the mass at each state on paths that have not yet returned. The sum of these
vectors up to a finite horizon is bounded by a stationary vector scaled to have value one at the
initial state. This gives integrability without assuming aperiodicity or a return-time estimate.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal
open MathlibExt.Probability.MarkovChainConstruction MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.FiniteMarkovChainConvergence MathlibExt.Probability.AbelResolvent

namespace StochasticMatrix

variable {M : ℕ}
local notation "S" => Fin (M + 1)
local notation "Ω" => ℕ → S
local notation "X" => (fun (n : ℕ) (ω : Ω) ↦ ω n)
local notation "ℙ[" P ", " y "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac y)
local notation "R[" y "]" => hittingAfter X ({y} : Set S) 1

private abbrev alive (y : S) (n : ℕ) : Set Ω := {ω | (n : WithTop ℕ) < R[y] ω}
private abbrev atState (n : ℕ) (z : S) : Set Ω := {ω | ω n = z}
private noncomputable abbrev mass (P : StochasticMatrix M) (y : S) (n : ℕ) (z : S) :=
  (ℙ[P, y]).real (alive y n ∩ atState n z)

private lemma alive_past (P : StochasticMatrix M) (y : S) (n : ℕ) :
    MeasurableSet[Filtration.piLE n] (alive y n) := by
  have hs : IsStoppingTime Filtration.piLE (R[y]) := Adapted.isStoppingTime_hittingAfter
    (isFiniteMarkovChain_markovChainMeasure P y).adapted (measurableSet_singleton _)
  rw [show alive y n = {ω | R[y] ω ≤ (n : WithTop ℕ)}ᶜ by ext; simp [alive]]
  exact (hs n).compl

private lemma alive_iff (ω : Ω) (y : S) (n : ℕ) :
    ω ∈ alive y n ↔ ∀ j, 1 ≤ j → j ≤ n → ω j ≠ y := by
  have he := hittingAfter_le_iff (u := X) (s := {y}) (n := 1) (i := n) (ω := ω)
  exact (not_le.symm.trans (not_congr he)).trans (by simp [Set.mem_Icc])

private lemma meas_state (n : ℕ) (z : S) : MeasurableSet (atState n z) :=
  measurableSet_eq_fun (measurable_pi_apply n) measurable_const

private lemma mass_zero (P : StochasticMatrix M) (y z : S) :
    mass P y 0 z = if z = y then 1 else 0 := by
  classical
  have h : alive y 0 = Set.univ := Set.eq_univ_of_forall fun ω ↦ (alive_iff ω y 0).2 (by omega)
  have he : atState 0 z =ᵐ[ℙ[P, y]] (if z = y then Set.univ else ∅) := by
    filter_upwards [ae_eval_zero_markovChainMeasure P y] with ω hω
    by_cases hz : z = y
    · subst z; simp [hω]
    · simp [hω, hz, Ne.symm hz]
  simp only [mass, h, Set.univ_inter, Measure.real_def, measure_congr he]
  split <;> simp

private lemma integrate_state (P : StochasticMatrix M) (y : S) (n : ℕ) (g : S → ℝ) :
    ∫ ω in alive y n, g (ω n) ∂ℙ[P, y] = ∑ w, mass P y n w * g w := by
  classical
  have expand (ω : Ω) : g (ω n) = ∑ w, (atState n w).indicator (fun _ ↦ g w) ω := by
    simp [Set.indicator_apply, atState]
  simp_rw [expand]
  rw [integral_finsetSum _ (fun w _ ↦ (integrable_const _).indicator (meas_state n w))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [setIntegral_indicator (meas_state n w), setIntegral_const]; rfl

private lemma mass_succ (P : StochasticMatrix M) (y : S) (n : ℕ) (z : S) :
    mass P y (n + 1) z = if z = y then 0 else ∑ w, mass P y n w * P.prob w z := by
  classical
  let μ := ℙ[P, y]
  by_cases hz : z = y
  · subst z
    have h : alive y (n + 1) ∩ atState (n + 1) y = ∅ := Set.eq_empty_iff_forall_notMem.2
      fun ω hω ↦ (alive_iff ω y _).1 hω.1 _ (by omega) le_rfl hω.2
    simp [mass, h]
  simp only [hz, ite_false]
  have hset : alive y (n + 1) ∩ atState (n + 1) z = alive y n ∩ atState (n + 1) z := by
    ext ω
    constructor
    · exact fun h ↦ ⟨(alive_iff ω y n).2 (fun j hj hj' ↦
        (alive_iff ω y _).1 h.1 j hj (by omega)), h.2⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨(alive_iff ω y _).2 ?_, h₂⟩
      intro j hj hj'
      obtain h | rfl := Nat.lt_or_eq_of_le hj'
      · exact (alive_iff ω y n).1 h₁ j hj (by omega)
      · exact fun h ↦ hz ((show ω (n + 1) = z from h₂).symm.trans h)
  change μ.real _ = _
  rw [hset, ← integrate_state]
  let F := (atState (n + 1) z).indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable F μ := (integrable_const 1).indicator (meas_state _ _)
  have hF : μ.real (alive y n ∩ atState (n + 1) z) = ∫ ω in alive y n, F ω ∂μ := by
    dsimp only [F]
    rw [setIntegral_indicator (meas_state _ _), setIntegral_const]; simp
  rw [hF, ← setIntegral_condExp (Filtration.piLE.le n) hi (alive_past P y n)]
  apply integral_congr_ae
  have h := (isFiniteMarkovChain_markovChainMeasure P y).markov_prop n z
  have hFe : F = (fun ω : Ω ↦ if ω (n + 1) = z then (1 : ℝ) else 0) := by
    funext ω; simp [F, Set.indicator_apply, atState]
  rw [hFe]
  exact ae_restrict_of_ae h

-- The mass accumulated off the return state solves the balance equations there. The missing
-- equation follows by summing all rows, since the transition matrix preserves total mass.
private lemma cycle_series (P : StochasticMatrix M) (y : S) (π : S → ℝ)
    (hpos : ∀ z, 0 < π z) (hπ : π ᵥ* P.toMatrix = π) :
    let v (z : S) := ∑' n, mass P y n z
    (∀ z, Summable (fun n ↦ mass P y n z)) ∧ v y = 1 ∧ v ᵥ* P.toMatrix = v := by
  classical
  let m := mass P y
  let v (z : S) := ∑' n, m n z
  have stat (z) : ∑ w, π w * P.prob w z = π z := congrFun hπ z
  have hpartial (N : ℕ) (z : S) : (∑ k ∈ Finset.range N, m k z) ≤ π z / π y := by
    induction N generalizing z with
    | zero => simpa using (div_nonneg (hpos z).le (hpos y).le)
    | succ N ih =>
      rw [Finset.sum_range_succ']
      by_cases hz : z = y
      · subst z; simp [m, mass_zero, mass_succ, (hpos y).ne']
      · simp only [m, mass_zero, mass_succ, hz, ite_false, add_zero]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
        calc
          _ ≤ ∑ w, (π w / π y) * P.prob w z := Finset.sum_le_sum fun w _ ↦
            mul_le_mul_of_nonneg_right (ih w) (P.nonneg w z)
          _ = _ := by simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, stat]
  have hs (z) : Summable (fun n ↦ m n z) := summable_of_sum_range_le
    (fun _ ↦ ENNReal.toReal_nonneg) (fun N ↦ hpartial N z)
  have hvy : v y = 1 := by
    dsimp only [v]
    rw [(hs y).tsum_eq_zero_add]; simp [m, mass_zero, mass_succ]
  have hoff (z) (hz : z ≠ y) : (v ᵥ* P.toMatrix) z = v z := by
    conv_rhs => dsimp only [v]; rw [(hs z).tsum_eq_zero_add]
    simp only [m, mass_zero, mass_succ, hz, ite_false, zero_add]
    rw [Summable.tsum_finsetSum (fun w _ ↦ (hs w).mul_right (P.prob w z))]
    simp only [tsum_mul_right]; rfl
  refine ⟨hs, hvy, funext fun z ↦ ?_⟩
  by_cases h : z = y
  · subst z
    have total : ∑ z, (v ᵥ* P.toMatrix) z = ∑ z, v z := by
      simp only [vecMul, dotProduct]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, toMatrix, P.row_sum, mul_one]
    have other : ∑ z ∈ Finset.univ.erase y, (v ᵥ* P.toMatrix) z =
        ∑ z ∈ Finset.univ.erase y, v z := Finset.sum_congr rfl fun z hz ↦
          hoff z (Finset.mem_erase.mp hz).1
    have ht := Finset.sum_erase_add _ (fun z ↦ (v ᵥ* P.toMatrix) z) (Finset.mem_univ y)
    rw [total, other, ← Finset.sum_erase_add _ v (Finset.mem_univ y)] at ht
    linarith
  · exact hoff z h

local notation "V[" P ", " y ", " z "]" => ∫⁻ ω, ∑' n : ℕ,
  Set.indicator (Set.ofPred fun p : Ω ↦ (n : WithTop ℕ) < R[y] p ∧ p n = z) 1 ω ∂ℙ[P, y]
local notation "T[" P ", " y "]" => ∫⁻ ω, ENat.toENNReal (R[y] ω) ∂ℙ[P, y]

private lemma occupation_eq (P : StochasticMatrix M) (y z : S)
    (hs : Summable (fun n ↦ mass P y n z)) :
    V[P, y, z] = ENNReal.ofReal (∑' n, mass P y n z) := by
  let A (k : ℕ) := alive y k ∩ atState k z
  have hm (k) : MeasurableSet (A k) :=
    ((Filtration.piLE.le k) _ (alive_past P y k)).inter (meas_state k z)
  change (∫⁻ ω, ∑' n, (A n).indicator 1 ω ∂ℙ[P, y]) = _
  rw [lintegral_tsum fun n ↦ (measurable_one.indicator (hm n)).aemeasurable,
    ENNReal.ofReal_tsum_of_nonneg (f := fun n ↦ mass P y n z) (fun _ ↦ ENNReal.toReal_nonneg) hs]
  exact tsum_congr fun n ↦ (lintegral_indicator_one (hm n)).trans
    (ofReal_measureReal (μ := ℙ[P, y]) (s := A n) (measure_ne_top _ _)).symm

private lemma total_occupation (P : StochasticMatrix M) (y : S)
    (hs : ∀ z, Summable (fun n ↦ mass P y n z)) :
    T[P, y] = ENNReal.ofReal (∑ z, ∑' n, mass P y n z) := by
  let μ := ℙ[P, y]
  have hm (k) : MeasurableSet (alive y k) := (Filtration.piLE.le k) _ (alive_past P y k)
  have hsum (n) : μ.real (alive y n) = ∑ z, mass P y n z := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using integrate_state P y n (fun _ ↦ 1)
  rw [lintegral_enat_eq_tsum (T := R[y]) μ hm, ← Summable.tsum_finsetSum (fun z _ ↦ hs z),
    ENNReal.ofReal_tsum_of_nonneg (f := fun n ↦ ∑ z, mass P y n z)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (summable_sum (fun z _ ↦ hs z))]
  refine tsum_congr fun n ↦ ?_
  rw [← hsum, ofReal_measureReal]

/-- **Stationary law from a return cycle.** Let $P$ be an irreducible Markov chain on a nonempty
finite state space. It has a unique stationary probability vector $\pi$ with $\pi(z)>0$ for every
state $z$. Start the chain at any state $y$, let $R_y=\inf\{n\ge1:X_n=y\}$, and let $v_y(z)$
be the expected number of visits to $z$ at times $0\le k<R_y$. Then $v_yP=v_y$, $v_y(y)=1$, and
$\sum_z v_y(z)=\mathbb E_y[R_y]<\infty$. For each $z$, $\pi(z)=v_y(z)/\mathbb E_y[R_y]$;
in particular $\pi(y)=1/\mathbb E_y[R_y]$.

Sources:
- D. A. Levin and Y. Peres, with E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
  [§1.5, Proposition 1.14, Corollary 1.17 and Proposition 1.19, pp. 11–13](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=27).
- R. Durrett, *Probability: Theory and Examples*, 5th ed.,
  [Theorem 5.5.11, p. 306](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=314). -/
public theorem stationary_law_from_return_cycle (P : StochasticMatrix M) (hirr : P.IsIrreducible) :
    ∃ π : Distribution M, P.IsStationary π ∧ (∀ η, P.IsStationary η → η = π) ∧
      (∀ z, 0 < π.val z) ∧ ∀ y,
      let v := fun z ↦ V[P, y, z]
      let t := T[P, y]
      (∀ z, ∑ w, v w * ENNReal.ofReal (P.prob w z) = v z) ∧ v y = 1 ∧
        (∑ z, v z) = t ∧ t < ⊤ ∧ (∀ z, π.val z = (v z).toReal / t.toReal) ∧
        π.val y = 1 / t.toReal := by
  classical
  have hP : P.toMatrix ∈ rowStochastic ℝ S := mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩
  have reach (x y : S) : ∃ n, 0 < (P.toMatrix ^ n) x y := by
    obtain ⟨n, -, hn⟩ := hirr x y
    exact ⟨n, by rwa [← P.matPow_eq_pow]⟩
  obtain ⟨π, ⟨hπ0, hπ1, hπ⟩, huniq⟩ := existsUnique_stationary_of_reachable hP (reach · 0)
  have pos (z : S) : 0 < π z := by
    obtain ⟨i, -, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hπ0 i)).mp (hπ1 ▸ zero_lt_one)
    obtain ⟨n, hn⟩ := reach i z
    rw [← sum_mul_pow_apply_eq_self hπ n z]
    exact (mul_pos hi hn).trans_le (Finset.single_le_sum (fun w _ ↦ mul_nonneg (hπ0 w)
      (nonneg_of_mem_rowStochastic (i := w) (j := z) (pow_mem hP n))) (Finset.mem_univ i))
  refine ⟨⟨π, hπ0, hπ1⟩, fun z ↦ congrFun hπ z, ?_, pos, ?_⟩
  · rintro ⟨η, hη0, hη1⟩ hη
    have he := huniq η ⟨hη0, hη1, funext hη⟩
    cases he; rfl
  intro y
  let u (z : S) := ∑' n, mass P y n z
  obtain ⟨hs, (huy : u y = 1), (hu : u ᵥ* P.toMatrix = u)⟩ := cycle_series P y π pos hπ
  have hu0 (z) : 0 ≤ u z := tsum_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
  let c := ∑ z, u z
  have hc : 0 < c := (huy ▸ zero_lt_one : 0 < u y).trans_le
    (Finset.single_le_sum (fun z _ ↦ hu0 z) (Finset.mem_univ y))
  have hnorm : (fun z ↦ u z / c) = π := by
    apply huniq
    refine ⟨fun z ↦ div_nonneg (hu0 z) hc.le, ?_, funext fun z ↦ ?_⟩
    · rw [← Finset.sum_div]; exact div_self hc.ne'
    · change ∑ w, u w / c * P.prob w z = u z / c
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]; exact congrArg (· / c) (congrFun hu z)
  dsimp only
  simp_rw [occupation_eq P y _ (hs _), total_occupation P y hs]
  change (∀ z, ∑ w, ENNReal.ofReal (u w) * ENNReal.ofReal (P.prob w z) = ENNReal.ofReal (u z)) ∧ _
  refine ⟨?_, by change ENNReal.ofReal (u y) = 1; simp [huy], ?_, ENNReal.ofReal_lt_top, ?_, ?_⟩
  · intro z
    simp_rw [← ENNReal.ofReal_mul (hu0 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ mul_nonneg (hu0 w) (P.nonneg w z)]
    exact congrArg ENNReal.ofReal (congrFun hu z)
  · exact (ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ hu0 w)).symm
  · intro z
    change π z = (ENNReal.ofReal (u z)).toReal / (ENNReal.ofReal c).toReal
    simpa [hu0, hc.le] using (congrFun hnorm z).symm
  · change π y = 1 / (ENNReal.ofReal c).toReal
    simpa [huy, hc.le] using (congrFun hnorm y).symm

end StochasticMatrix
