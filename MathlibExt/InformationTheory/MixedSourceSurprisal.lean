/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

/-- **A fixed-component iid mixture retains the generating entropy in its information spectrum.**
On a finite alphabet take finitely many strictly positive probability laws and positive prior
weights adding to one. Pick one component for the entire stream. Under any fixed generating
component, the negative log of the marginal mixture likelihood of the first $n$ symbols,
divided by $n$, converges almost surely to that component's entropy in nats. The conclusion
in fact needs only identically distributed, pairwise independent draws under that component.
The variables are measurable and single symbols are measurable events on a probability space.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.2, p. 265, asks for convergence in distribution of
normalized information and the compression limit for a mixture of iid sources. The componentwise
almost-sure limit in nats for finite positive laws under pairwise independence is proved here;
no fixed-rate compression claim is made.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mixed_source_surprisal {J X Ω : Type*} [Fintype J] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : J → X → ℝ) (w : J → ℝ) (hp : ∀ j x, 0 < p j x)
    (pn : ∀ j, ∑ x, p j x = 1) (hw : ∀ j, 0 < w j) (wn : ∑ j, w j = 1) (j : J)
    (Z : ℕ → Ω → X) (mz : ∀ i, Measurable (Z i)) (ind : ∀ i k, i ≠ k → IndepFun (Z i) (Z k) μ)
    (iid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (law : ∀ x, μ.real {ω | Z 0 ω = x} = p j x) :
    let L := fun k n ω => ∏ i ∈ range n, p k (Z i ω)
    let M := fun n ω => ∑ k, w k * L k n ω
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => -log (M n ω) / n) atTop (𝓝 (-(∑ x, p j x * log (p j x)))) := by
  classical
  intro L M
  let _ : Nonempty J := ⟨j⟩
  let hit := fun x (a : X) => if a=x then (1:ℝ) else 0
  have freq x : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (∑ i ∈ range n,hit x (Z i ω))/n) atTop (𝓝 (p j x)) := by
    have me : Measurable (hit x) :=
      Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
    have im : Integrable (hit x ∘ Z 0) μ := Integrable.mono' (integrable_const 1)
      ((me.comp (mz 0)).aestronglyMeasurable) (ae_of_all _ fun ω => by
        dsimp [hit,Function.comp_def]; split <;> norm_num)
    have h := strong_law_ae_real (μ := μ) (fun i => hit x ∘ Z i) im
      (fun i k ne => (ind i k ne).comp me me)
      (fun i => (iid i).comp me)
    have eq : hit x ∘ Z 0 = ({ω | Z 0 ω=x} : Set Ω).indicator (fun _ => (1:ℝ)) := by
      funext ω; by_cases z : Z 0 ω=x <;> simp [hit,Set.indicator,z]
    have m : MeasurableSet {ω | Z 0 ω=x} := mz 0 (measurableSet_singleton _)
    rw [eq,integral_indicator_const _ m,smul_eq_mul,mul_one,law] at h; exact h
  filter_upwards [ae_all_iff.mpr freq] with ω ev
  let F := fun k n => log (L k n ω)/(n:ℝ)
  let v := fun k => ∑ x,p j x*log (p k x)
  have lim k : Tendsto (F k) atTop (𝓝 (v k)) := by
    have h := tendsto_finsetSum univ (fun x _ => (ev x).mul_const (log (p k x)))
    apply h.congr; intro n; dsimp only [F,L]; rw [log_prod (fun i _ => (hp _ _).ne')]
    simp_rw [div_mul_eq_mul_div,sum_mul,← sum_div]; congr 1; rw [sum_comm]; simp [hit,ite_mul]
  have top k : v k≤v j := by
    have atom x : p j x*log (p k x)-p j x*log (p j x) ≤ p k x-p j x := by
      have h := mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (div_pos (hp k x) (hp j x))) (hp j x).le
      rw [log_div (hp k x).ne' (hp j x).ne'] at h
      have eq : p j x*(p k x/p j x)=p k x := by field_simp [(hp j x).ne']
      nlinarith
    have hh := sum_le_sum (s := univ) fun x _ => atom x
    simp only [sum_sub_distrib,pn,sub_self] at hh; dsimp only [v]; linarith
  have vmax : univ.sup' univ_nonempty v=v j :=
    le_antisymm (sup'_le _ _ (fun k _ => top k)) (le_sup' _ (mem_univ j))
  have upper := Tendsto.finset_sup'_nhds_apply univ_nonempty (fun k _ => lim k); rw [vmax] at upper
  have lower := (tendsto_const_div_atTop_nhds_zero_nat (log (w j))).add (lim j)
  rw [zero_add] at lower
  have lp k n : 0<L k n ω := prod_pos (fun i _ => hp _ _)
  have mp n : 0<M n ω := sum_pos (fun k _ => mul_pos (hw k) (lp k n)) univ_nonempty
  have lg : Tendsto (fun n : ℕ => log (M n ω)/n) atTop (𝓝 (v j)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
    · intro n
      have z := single_le_sum (s := univ) (fun k _ => (mul_pos (hw k) (lp k n)).le) (mem_univ j)
      have h := log_le_log (mul_pos (hw j) (lp j n)) z; rw [log_mul (hw _).ne' (lp _ _).ne'] at h
      change log (w j)/n+F j n≤_; dsimp [F]; rw [← add_div]
      exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
    · intro n; obtain ⟨k,hk,b⟩ := exists_mem_eq_sup' univ_nonempty (fun k => L k n ω)
      have le i : L i n ω ≤ L k n ω := b ▸ le_sup' (fun k => L k n ω) (mem_univ i)
      have z := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (le i) (hw i).le
      rw [← sum_mul,wn,one_mul] at z
      exact (div_le_div_of_nonneg_right (log_le_log (mp n) z) (Nat.cast_nonneg n)).trans
        (le_sup' (fun i => F i n) hk)
  simpa only [Pi.neg_apply,neg_div] using lg.neg

end InformationTheory
