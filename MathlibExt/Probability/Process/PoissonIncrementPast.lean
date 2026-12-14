/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BlumenthalZeroOne
public import MathlibExt.Probability.Process.PoissonProcess
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Data.Finset.Sort

/-!
# A Poisson increment and the natural filtration

To recover finitely many count coordinates from earlier increments, sort their times and add both
ends of the future interval. Duplicate times cause no problem: the increment over them is zero.
-/

public section

open MeasureTheory Filter Finset
open scoped NNReal
open MathlibExt.Probability.BlumenthalZeroOne (naturalFiltration)

namespace ProbabilityTheory.IsPoissonProcess

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℝ≥0 → Ω → ℕ} {r s t : ℝ≥0}

-- Grid indexed by ℕ: start at zero, visit the observations in order, reach s, then stay at t.
private noncomputable def grid (A : Finset (Set.Iic s)) (t : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | k + 1 => if h : k < A.card then (A.orderEmbOfFin rfl ⟨k, h⟩).val
      else if k = A.card then s else t

private lemma grid_mono (A : Finset (Set.Iic s)) (hst : s ≤ t) : Monotone (grid A t) := by
  apply monotone_nat_of_le_succ
  rintro (_ | k)
  · exact zero_le
  · by_cases hk : k < A.card
    · by_cases hnext : k + 1 < A.card
      · simp only [grid, hk, hnext, dite_true]
        apply Subtype.coe_le_coe.mpr
        apply (A.orderEmbOfFin rfl).monotone; exact Nat.le_succ k
      · have he : k + 1 = A.card := by omega
        simp only [grid, hk, dite_true, he, lt_self_iff_false, dite_false, ite_true]
        exact (A.orderEmbOfFin rfl ⟨k, hk⟩).property
    · have hn : ¬ k + 1 < A.card := by omega
      have hne : k + 1 ≠ A.card := by omega
      simp only [grid, hk, hn, hne, dite_false, ite_false]
      split <;> first | exact hst | rfl

omit [IsProbabilityMeasure P] in
private lemma indep_past_block (hN : IsPoissonProcess N r P) (hm : ∀ u, Measurable (N u))
    (hst : s ≤ t) (A : Finset (Set.Iic s)) :
    IndepFun (fun ω ↦ (N t ω : ℝ) - N s ω) (fun ω (u : A) ↦ (N u.val.val ω : ℝ)) P := by
  classical
  let g := grid A t
  let j := A.card + 1
  let d (k : ℕ) (ω : Ω) := N (g (k + 1)) ω - N (g k) ω
  have hmono : Monotone g := grid_mono A hst
  have hd : iIndepFun d P := hN.hasIndepIncrements.nat hmono
  have hblock := hd.indepFun_finset {j} (range j) (by simp) (fun k ↦ (hm _).sub (hm _))
  let rank (u : A) := (A.orderIsoOfFin rfl).symm u
  let past (v : range j → ℕ) (u : A) : ℝ :=
    ∑ k ∈ range ((rank u).val + 1), (if h : k < j then (v ⟨k, mem_range.mpr h⟩ : ℝ) else 0)
  let future (v : ({j} : Finset ℕ) → ℕ) : ℝ := v ⟨j, mem_singleton_self _⟩
  have hpair := hblock.comp (measurable_of_countable future) (measurable_of_countable past)
  apply hpair.congr
  · filter_upwards [hN.ae_monotone] with ω hω
    change (N (g (j + 1)) ω - N (g j) ω : ℕ) = (_ : ℝ)
    have h1 : g j = s := by simp [g, j, grid]
    have h2 : g (j + 1) = t := by simp [g, j, grid]
    rw [h1, h2, Nat.cast_sub (hω hst)]
  · filter_upwards [hN.ae_zero, hN.ae_monotone] with ω h0 hω
    funext u
    have hrank := (rank u).isLt
    have hg : g ((rank u).val + 1) = u.val.val := by
      simp only [g, grid, hrank, dite_true, Fin.eta]
      exact congrArg (fun h : A ↦ h.val.val) ((A.orderIsoOfFin rfl).apply_symm_apply u)
    change past (fun k ↦ d k.val ω) u = _
    calc
      _ = ∑ k ∈ range ((rank u).val + 1), (d k ω : ℝ) := by
        apply sum_congr rfl; intro k hk
        have hkj : k < j := by have := mem_range.mp hk; dsimp [j]; omega
        simp [hkj]
      _ = ((∑ k ∈ range ((rank u).val + 1), d k ω : ℕ) : ℝ) := by push_cast; rfl
      _ = _ := by
        have htel : ∑ k ∈ range ((rank u).val + 1), d k ω =
            N (g ((rank u).val + 1)) ω - N (g 0) ω :=
          sum_range_tsub (hω.comp hmono) _
        simp [htel, hg, g, grid, h0]

/-- **Independence from the observed Poisson counts.** Let $N$ be a Poisson process of rate
$r>0$ with measurable count coordinates on a probability space. For $0\le s\le t$, the real
increment $N_t-N_s$ is independent of $\sigma(N_u:0\le u\le s)$ and agrees almost surely
with the nonnegative count increment.

Sources:
- L. Naranjo, *Stochastic Foundations for Finance*, Poisson Processes,
  [Definition](https://lorenzonaranjo.com/class-materials/stochastic-processes/notes/poisson-processes.html#definition) and
  [Martingales of the Poisson Process](https://lorenzonaranjo.com/class-materials/stochastic-processes/notes/poisson-processes.html#martingales-of-the-poisson-process):
  independence from the observed past for $s<t$. The hypothesis $r>0$ follows Naranjo's
  convention and is not needed by the proof. The case $s=t$ and the almost-sure identification
  with the count increment are included here.
- R. Durrett, *Probability: Theory and Examples*, 5th ed.,
  [§2.1, Theorems 2.1.7 and 2.1.10, pp. 46–47](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=54): independence of
  $\sigma$-fields generated by independent $\pi$-systems, and of measurable functions of
  disjoint independent blocks, respectively. These are proof ingredients, not the Poisson
  statement itself. -/
theorem indep_future_increment_natural_past (hN : IsPoissonProcess N r P) (_hr : 0 < r)
    (hm : ∀ u, Measurable (N u)) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ (N t ω : ℝ) - N s ω) inferInstance)
      (naturalFiltration (fun u ω ↦ (N u ω : ℝ))
        (fun u ↦ (measurable_of_countable _).comp (hm u)) s) P ∧
      (fun ω ↦ (N t ω : ℝ) - N s ω) =ᵐ[P] fun ω ↦ ((N t ω - N s ω : ℕ) : ℝ) := by
  refine ⟨?_, hN.ae_monotone.mono fun ω hω ↦ (Nat.cast_sub (hω hst)).symm⟩
  have hmR (u) : Measurable (fun ω ↦ (N u ω : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hm u)
  have hi := IndepFun.indepFun_process (P := P) (X := fun ω ↦ (N t ω : ℝ) - N s ω)
    (Y := fun (u : Set.Iic s) ω ↦ (N u.val ω : ℝ)) ((hmR t).sub (hmR s))
    (fun u ↦ hmR u.val) (indep_past_block hN hm hst)
  apply indep_of_indep_of_le_right hi
  apply iSup₂_le; intro u hu
  let path (ω : Ω) (i : Set.Iic s) := (N i.val ω : ℝ)
  change MeasurableSpace.comap ((fun f : Set.Iic s → ℝ ↦ f ⟨u, hu⟩) ∘ path) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_pi_apply _))

end ProbabilityTheory.IsPoissonProcess
