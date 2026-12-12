/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Germinal-center competitive affinity exclusion

Defines the parameters, states, Michaelis–Menten uptake, break-even thresholds, vector field,
forward solutions and single-clone candidate equilibrium. For positive supply, clearance,
clonal loss, consumption coefficients and affinities, maximal division above clonal loss,
and strictly decreasing affinities, the theorem proves ordered positive thresholds and
excludes equilibrium coexistence. Every forward solution with positive initial abundances
and antigen is bounded, has positive antigen `liminf`, and loses every lower-affinity clone.
The single-clone candidate is an equilibrium, is positive exactly below the supply threshold,
and is the unique positive equilibrium supported on clone `1`.

Sources: S. B. Hsu, S. Hubbell and P. Waltman, "A mathematical theory for single-nutrient
competition in continuous cultures of micro-organisms", SIAM Journal on Applied Mathematics
32(2) (1977), 366–383, https://doi.org/10.1137/0132030; H. L. Smith and P. Waltman, The Theory
of the Chemostat: Dynamics of Microbial Competition, Cambridge University Press (1995),
Chapter 2, https://doi.org/10.1017/CBO9780511530043; T. B. Kepler and A. S. Perelson,
"Somatic hypermutation in B cells: an optimal control treatment", Journal of Theoretical
Biology 164(1) (1993), 37–64, https://doi.org/10.1006/jtbi.1993.1139.
-/

@[expose] public section

namespace WantedExt.Biology.GerminalCenterAffinityExclusionWanted

open Filter
open scoped Topology BigOperators

/-- Parameters of the germinal-center competition model with `n` clones: common maximal
division rate `rhomax` (`ρ_max`), clonal loss rate `dB` (`d_B`), antigen supply rate `SA`
(`S_A`), antigen clearance rate `dA` (`d_A`), consumption coefficients `gamma i` (`γ_i`) and
binding affinities `K i` (`K_i`). The structure imposes no sign or ordering constraints. -/
structure Params (n : ℕ) where
  rhomax : ℝ
  dB : ℝ
  SA : ℝ
  dA : ℝ
  gamma : Fin n → ℝ
  K : Fin n → ℝ

/-- Clonal abundances `B` and shared antigen `A`: `z.1 i = B_i`, `z.2 = A`. -/
abbrev State (n : ℕ) := (Fin n → ℝ) × ℝ

/-- Michaelis–Menten uptake rate of clone `i` at antigen level `A`:
`ρ_max K_i A / (1 + K_i A)`. -/
noncomputable def uptake {n : ℕ} (p : Params n) (A : ℝ) (i : Fin n) : ℝ :=
  p.rhomax * p.K i * A / (1 + p.K i * A)

/-- Break-even antigen threshold of clone `i`: `A_i^* = d_B / (K_i (ρ_max - d_B))`. -/
noncomputable def breakEven {n : ℕ} (p : Params n) (i : Fin n) : ℝ :=
  p.dB / (p.K i * (p.rhomax - p.dB))

/-- The competition vector field: `B_i' = (uptake_i(A) - d_B) B_i` and
`A' = S_A - d_A A - ∑ i, γ_i uptake_i(A) B_i`. -/
noncomputable def field {n : ℕ} (p : Params n) (z : State n) : State n :=
  ((fun i => (uptake p z.2 i - p.dB) * z.1 i),
    p.SA - p.dA * z.2 - ∑ i, p.gamma i * uptake p z.2 i * z.1 i)

/-- A forward integral curve; at time zero the derivative is taken within `[0, ∞)`. -/
def IsSolution {n : ℕ} (p : Params n) (z : ℝ → State n) : Prop :=
  IsIntegralCurveOn z (fun _ => field p) (Set.Ici 0)

/-- The single-clone equilibrium where only clone `1` (index `0`) survives, with
`A^* = A_1^*` and `B_1^* = (S_A - d_A A_1^*) / (γ_1 d_B)`. -/
noncomputable def singleClone {n : ℕ} (p : Params (n + 2)) : State (n + 2) :=
  ((fun i => if i = 0 then (p.SA - p.dA * breakEven p 0) / (p.gamma 0 * p.dB) else 0),
    breakEven p 0)

private theorem uptake_eq_loss {n : ℕ} (p : Params n) (i : Fin n)
    (hrho : p.dB < p.rhomax) (hdB : 0 < p.dB) (hK : 0 < p.K i) (A : ℝ) :
    uptake p A i = p.dB ↔ A = breakEven p i := by
  have hden : p.K i * (p.rhomax - p.dB) ≠ 0 :=
    ne_of_gt (mul_pos hK (sub_pos.mpr hrho))
  constructor
  · intro h
    have hd : 1 + p.K i * A ≠ 0 := by
      intro hz
      simp [uptake, hz] at h
      exact hdB.ne' h.symm
    have hm := (div_eq_iff hd).mp h
    apply (eq_div_iff hden).mpr
    nlinarith [hm]
  · intro h
    subst A
    have hb : 0 < breakEven p i := div_pos hdB (mul_pos hK (sub_pos.mpr hrho))
    have hd : 1 + p.K i * breakEven p i ≠ 0 :=
      ne_of_gt (by positivity)
    apply (div_eq_iff hd).mpr
    have hm : breakEven p i * (p.K i * (p.rhomax - p.dB)) = p.dB :=
      (div_mul_cancel₀ _ hden)
    nlinarith [hm]

private theorem antigen_of_equilibrium {n : ℕ} (p : Params n) (e : State n)
    (hrho : p.dB < p.rhomax) (hdB : 0 < p.dB) (hK : ∀ i, 0 < p.K i)
    (he : field p e = 0) (i : Fin n) (hi : 0 < e.1 i) :
    e.2 = breakEven p i := by
  have h := congrArg (fun z : State n => z.1 i) he
  change (uptake p e.2 i - p.dB) * e.1 i = 0 at h
  exact (uptake_eq_loss p i hrho hdB (hK i) e.2).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hi.ne'))

private theorem solution_antigen_pos {n : ℕ} (p : Params n) (z : ℝ → State n)
    (hz : IsSolution p z) (hSA : 0 < p.SA) (hA : 0 < (z 0).2) :
    ∀ t, 0 ≤ t → 0 < (z t).2 := by
  have ha : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => (z t).2)
      (field p (z t)).2 (Set.Ici 0) t :=
    fun t ht => by simpa using (hz t ht).hasFDerivWithinAt.snd.hasDerivWithinAt
  have hnonneg : ∀ t, 0 ≤ t → 0 ≤ (z t).2 := by
    intro t ht
    have hf : ContinuousOn (fun t => -(z t).2) (Set.Icc 0 t) :=
      hz.continuousOn.snd.neg.mono (fun _ h => h.1)
    have hb := image_le_of_deriv_right_lt_deriv_boundary hf
      (fun x hx => (ha x hx.1).neg.mono (fun _ hy => hx.1.trans hy))
      (B := fun _ => 0) (B' := fun _ => 0) (by linarith)
      (fun x => hasDerivAt_const x 0) (fun x _ he => ?_)
      (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)
    · linarith
    · have he : (z x).2 = 0 := neg_eq_zero.mp he
      simpa [field, uptake, he] using neg_neg_of_pos hSA
  intro t ht
  by_cases h0 : t = 0
  · simpa [h0] using hA
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
  refine lt_of_le_of_ne (hnonneg t ht) ?_
  intro he
  have hmin : IsLocalMin (fun t => (z t).2) t := by
    filter_upwards [Ici_mem_nhds htpos] with s hs
    simpa [← he] using hnonneg s hs
  have hd := hmin.hasDerivAt_eq_zero ((ha t ht).hasDerivAt (Ici_mem_nhds htpos))
  have hAzero : (z t).2 = 0 := he.symm
  exact hSA.ne' (by simpa [field, uptake, hAzero] using hd)

private theorem solution_clones_pos {n : ℕ} (p : Params n) (z : ℝ → State n)
    (hz : IsSolution p z) (hrho : 0 < p.rhomax) (hK : ∀ i, 0 < p.K i)
    (hA : ∀ t, 0 ≤ t → 0 < (z t).2) (hB : ∀ i, 0 < (z 0).1 i) :
    ∀ t, 0 ≤ t → ∀ i, 0 < (z t).1 i := by
  have hb : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun t => (z t).1 i)
      ((uptake p (z t).2 i - p.dB) * (z t).1 i) (Set.Ici 0) t :=
    fun t ht i => by
      simpa [field] using hasDerivWithinAt_pi.mp
        (hz t ht).hasFDerivWithinAt.fst.hasDerivWithinAt i
  intro t ht i
  have hc : ContinuousOn (fun x => (z x).1 i) (Set.Ici 0) :=
    fun x hx => (hb x hx i).continuousWithinAt
  have hf : ContinuousOn (fun t => -(z t).1 i * Real.exp (p.dB * t)) (Set.Icc 0 t) :=
    (hc.neg.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mono
      (fun _ h => h.1)
  have hd : ∀ x ∈ Set.Ico 0 t, HasDerivWithinAt
      (fun t => -(z t).1 i * Real.exp (p.dB * t))
      (uptake p (z x).2 i * (-(z x).1 i * Real.exp (p.dB * x))) (Set.Ici x) x := by
    intro x hx
    convert ((hb x hx.1 i).neg.mul
      (((hasDerivAt_id x).const_mul p.dB).exp.hasDerivWithinAt)).mono
      (show Set.Ici x ⊆ Set.Ici 0 from fun _ hy => hx.1.trans hy) using 1
    · ext y
      simp only [Pi.mul_apply, Pi.neg_apply, id_eq]
    · simp only [Pi.neg_apply, id_eq]
      ring
  have hu : ∀ x, 0 ≤ x → 0 < uptake p (z x).2 i := by
    intro x hx
    exact div_pos (mul_pos (mul_pos hrho (hK i)) (hA x hx))
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_pos (hK i) (hA x hx)).le)
  have bound := image_le_of_deriv_right_lt_deriv_boundary hf hd
    (B := fun _ => -(z 0).1 i) (B' := fun _ => 0) (by simp)
    (fun x => hasDerivAt_const x _) (fun x hx he => ?_)
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)
  · have hprod : 0 < (z t).1 i * Real.exp (p.dB * t) := by linarith [hB i]
    exact (mul_pos_iff.mp hprod).resolve_right (by
      intro h
      exact (Real.exp_pos _).not_gt h.2)
      |>.1
  · rw [he]
    exact mul_neg_of_pos_of_neg (hu x hx.1) (neg_neg_of_pos (hB i))

private theorem solution_mass_bound {n : ℕ} (p : Params n) (z : ℝ → State n)
    (hz : IsSolution p z) (hSA : 0 < p.SA) (hdB : 0 < p.dB) (hdA : 0 < p.dA)
    (hgamma : ∀ i, 0 < p.gamma i) (hA : ∀ t, 0 ≤ t → 0 < (z t).2)
    (hB : ∀ t, 0 ≤ t → ∀ i, 0 < (z t).1 i) :
    ∃ M, 0 < M ∧ ∀ t, 0 ≤ t → (z t).2 + ∑ i, p.gamma i * (z t).1 i ≤ M := by
  let W : ℝ → ℝ := fun t => (z t).2 + ∑ i, p.gamma i * (z t).1 i
  let m := min p.dA p.dB
  have hm : 0 < m := lt_min hdA hdB
  have hsum : ∀ t, 0 ≤ t → 0 ≤ ∑ i, p.gamma i * (z t).1 i := by
    intro t ht
    exact Finset.sum_nonneg fun i _ => (mul_pos (hgamma i) (hB t ht i)).le
  have hW0 : 0 < W 0 := add_pos_of_pos_of_nonneg (hA 0 le_rfl) (hsum 0 le_rfl)
  let M := W 0 + p.SA / m + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hMW : W 0 ≤ M := by dsimp [M]; linarith [div_pos hSA hm]
  have hMS : p.SA < m * M := by
    have : p.SA / m < M := by dsimp [M]; linarith
    simpa [mul_comm] using (div_lt_iff₀ hm).mp this
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt W
      (p.SA - p.dA * (z t).2 - p.dB * ∑ i, p.gamma i * (z t).1 i) (Set.Ici 0) t := by
    intro t ht
    have ha : HasDerivWithinAt (fun t => (z t).2) (field p (z t)).2 (Set.Ici 0) t := by
      simpa using (hz t ht).hasFDerivWithinAt.snd.hasDerivWithinAt
    have hb : ∀ i, HasDerivWithinAt (fun t => (z t).1 i)
        ((uptake p (z t).2 i - p.dB) * (z t).1 i) (Set.Ici 0) t := by
      intro i
      simpa [field] using hasDerivWithinAt_pi.mp
        (hz t ht).hasFDerivWithinAt.fst.hasDerivWithinAt i
    have hs : (∑ i, p.gamma i * ((uptake p (z t).2 i - p.dB) * (z t).1 i)) =
        (∑ i, p.gamma i * uptake p (z t).2 i * (z t).1 i) -
          p.dB * ∑ i, p.gamma i * (z t).1 i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    exact (ha.add (HasDerivWithinAt.fun_sum fun i _ => (hb i).const_mul (p.gamma i))).congr_deriv
      (by dsimp [field]; rw [hs]; ring)
  refine ⟨M, hM, ?_⟩
  intro t ht
  exact image_le_of_deriv_right_lt_deriv_boundary
    (fun x hx => (hd x hx.1).continuousWithinAt.mono (fun _ hy => hy.1))
    (fun x hx => (hd x hx.1).mono (fun _ hy => hx.1.trans hy))
    (B := fun _ => M) (B' := fun _ => 0) hMW (fun x => hasDerivAt_const x M)
    (fun x hx he => by
      have ha := mul_le_mul_of_nonneg_right (min_le_left p.dA p.dB) (hA x hx.1).le
      have hb := mul_le_mul_of_nonneg_right (min_le_right p.dA p.dB) (hsum x hx.1)
      change W x = M at he
      dsimp [W] at he
      change p.SA - p.dA * (z x).2 - p.dB * ∑ i, p.gamma i * (z x).1 i < 0
      dsimp [m] at hMS
      nlinarith)
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)

private theorem solution_antigen_lower {n : ℕ} (p : Params n) (z : ℝ → State n)
    (hz : IsSolution p z) (hrho : 0 < p.rhomax) (hSA : 0 < p.SA) (hdA : 0 < p.dA)
    (hgamma : ∀ i, 0 < p.gamma i) (hK : ∀ i, 0 < p.K i)
    (hA : ∀ t, 0 ≤ t → 0 < (z t).2) (hB : ∀ t, 0 ≤ t → ∀ i, 0 < (z t).1 i)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ t, 0 ≤ t → ∀ i, p.gamma i * (z t).1 i ≤ M) :
    ∃ a, 0 < a ∧ ∀ t, 0 ≤ t → a ≤ (z t).2 := by
  let C := p.dA + ∑ i, p.rhomax * p.K i * M
  have hC : 0 < C := add_pos_of_pos_of_nonneg hdA
    (Finset.sum_nonneg fun i _ => (mul_pos (mul_pos hrho (hK i)) hM).le)
  let a := min (z 0).2 (p.SA / (2 * C))
  have ha : 0 < a := lt_min (hA 0 le_rfl) (div_pos hSA (by positivity))
  have haC : C * a ≤ p.SA / 2 := by
    have := (le_div_iff₀ (mul_pos (by norm_num) hC)).mp (min_le_right (z 0).2 (p.SA / (2 * C)))
    change a * (2 * C) ≤ p.SA at this
    linarith
  have hcons : ∀ t, 0 ≤ t → (∑ i, p.gamma i * uptake p (z t).2 i * (z t).1 i) ≤
      (∑ i, p.rhomax * p.K i * M) * (z t).2 := by
    intro t ht
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hn : 0 ≤ p.rhomax * p.K i * (z t).2 := (mul_pos (mul_pos hrho (hK i)) (hA t ht)).le
    have hu : uptake p (z t).2 i ≤ p.rhomax * p.K i * (z t).2 :=
      div_le_self hn (by linarith [mul_pos (hK i) (hA t ht)])
    have h₁ := mul_le_mul_of_nonneg_left hu (mul_pos (hgamma i) (hB t ht i)).le
    have h₂ := mul_le_mul_of_nonneg_left (hbound t ht i) hn
    nlinarith [h₁, h₂]
  refine ⟨a, ha, ?_⟩
  intro t ht
  have hd : ∀ x, 0 ≤ x → HasDerivWithinAt (fun t => -(z t).2)
      (-(field p (z x)).2) (Set.Ici 0) x := by
    intro x hx
    have hp : HasDerivWithinAt (fun t => (z t).2) (field p (z x)).2 (Set.Ici 0) x := by
      simpa using (hz x hx).hasFDerivWithinAt.snd.hasDerivWithinAt
    exact hp.neg
  have h := image_le_of_deriv_right_lt_deriv_boundary
    (hz.continuousOn.snd.neg.mono (fun _ hx => hx.1))
    (fun x hx => (hd x hx.1).mono (fun _ hy => hx.1.trans hy))
    (B := fun _ => -a) (B' := fun _ => 0) (neg_le_neg (min_le_left _ _))
    (fun x => hasDerivAt_const x _) (fun x hx he => ?_)
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)
  · change -(z t).2 ≤ -a at h
    linarith
  · have he : (z x).2 = a := neg_inj.mp he
    have hc := hcons x hx.1
    rw [he] at hc
    dsimp [field]
    rw [he]
    dsimp [C] at haC
    linarith

private theorem uniform_uptake_gap {n : ℕ} (p : Params n) (i j : Fin n)
    (hrho : 0 < p.rhomax) (hi : 0 < p.K i) (hj : 0 < p.K j) (hij : p.K j < p.K i)
    (a M : ℝ) (ha : 0 < a) (hM : a ≤ M) :
    ∃ d, 0 < d ∧ ∀ A, a ≤ A → A ≤ M → d ≤ uptake p A i - uptake p A j := by
  let D := (1 + p.K i * M) * (1 + p.K j * M)
  have hMp : 0 < M := ha.trans_le hM
  have hD : 0 < D := mul_pos (by positivity) (by positivity)
  let d := p.rhomax * (p.K i - p.K j) * a / D
  have hd : 0 < d := div_pos (mul_pos (mul_pos hrho (sub_pos.mpr hij)) ha) hD
  refine ⟨d, hd, ?_⟩
  intro A hAl hAu
  have hAp : 0 < A := ha.trans_le hAl
  have hdi : 0 < 1 + p.K i * A := by positivity
  have hdj : 0 < 1 + p.K j * A := by positivity
  have hden : (1 + p.K i * A) * (1 + p.K j * A) ≤ D :=
    mul_le_mul (by nlinarith) (by nlinarith) hdj.le (by positivity)
  have hid : uptake p A i - uptake p A j =
      p.rhomax * (p.K i - p.K j) * A / ((1 + p.K i * A) * (1 + p.K j * A)) := by
    dsimp [uptake]
    field_simp; ring
  rw [hid]
  exact (div_le_div_of_nonneg_left (mul_pos (mul_pos hrho (sub_pos.mpr hij)) ha).le
    (mul_pos hdi hdj) hden).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hAl (mul_pos hrho (sub_pos.mpr hij)).le) (mul_pos hdi hdj).le)

private theorem solution_clone_extinct {n : ℕ} (p : Params n) (z : ℝ → State n)
    (hz : IsSolution p z) (i j : Fin n) (hrho : 0 < p.rhomax)
    (hi : 0 < p.K i) (hj : 0 < p.K j) (hij : p.K i < p.K j)
    (hB : ∀ t, 0 ≤ t → ∀ i, 0 < (z t).1 i)
    (a M N : ℝ) (ha : 0 < a) (hAl : ∀ t, 0 ≤ t → a ≤ (z t).2)
    (hAu : ∀ t, 0 ≤ t → (z t).2 ≤ M) (hBu : ∀ t, 0 ≤ t → (z t).1 j ≤ N) :
    Tendsto (fun t => (z t).1 i) atTop (𝓝 0) := by
  obtain ⟨d, hd, hgap⟩ := uniform_uptake_gap p j i hrho hj hi hij a M ha
    ((hAl 0 le_rfl).trans (hAu 0 le_rfl))
  let c := d / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let q : ℝ → ℝ := fun t => (z t).1 i / (z t).1 j
  let R : ℝ → ℝ := fun t => q t * Real.exp (c * t)
  have hR0 : 0 < R 0 := by
    dsimp [R, q]
    simpa using div_pos (hB 0 le_rfl i) (hB 0 le_rfl j)
  have hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt R
      ((uptake p (z t).2 i - uptake p (z t).2 j + c) * R t) (Set.Ici 0) t := by
    intro t ht
    have hb : ∀ k, HasDerivWithinAt (fun t => (z t).1 k)
        ((uptake p (z t).2 k - p.dB) * (z t).1 k) (Set.Ici 0) t := by
      intro k
      simpa [field] using hasDerivWithinAt_pi.mp
        (hz t ht).hasFDerivWithinAt.fst.hasDerivWithinAt k
    have hq : HasDerivWithinAt q
        ((uptake p (z t).2 i - uptake p (z t).2 j) * q t) (Set.Ici 0) t := by
      exact ((hb i).div (hb j) (hB t ht j).ne').congr_deriv (by
        dsimp [q]
        field_simp; ring)
    convert hq.mul (((hasDerivAt_id t).const_mul c).exp.hasDerivWithinAt) using 1
    · ext x
      simp [R, Pi.mul_apply]
    · dsimp [R]
      ring
  have hbound : ∀ t, 0 ≤ t → R t ≤ R 0 := by
    intro t ht
    exact image_le_of_deriv_right_lt_deriv_boundary
      (fun x hx => (hderiv x hx.1).continuousWithinAt.mono (fun _ hy => hy.1))
      (fun x hx => (hderiv x hx.1).mono (fun _ hy => hx.1.trans hy))
      (B := fun _ => R 0) (B' := fun _ => 0) le_rfl (fun x => hasDerivAt_const x _)
      (fun x hx he => by
        have h := hgap (z x).2 (hAl x hx.1) (hAu x hx.1)
        have hn : uptake p (z x).2 i - uptake p (z x).2 j + c < 0 := by
          dsimp [c]
          linarith
        rw [he]
        exact mul_neg_of_neg_of_pos hn hR0)
      (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)
  have hdecay : Tendsto (fun t => R 0 * Real.exp (-(c * t)) * N) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_mul (R 0)).mul_const N
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun t ht => (hB t ht i).le) ?_ hdecay
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hq := mul_le_mul_of_nonneg_right (hbound t ht) (Real.exp_pos (-(c * t))).le
  dsimp [R] at hq
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hq
  calc
    (z t).1 i = q t * (z t).1 j := (div_mul_cancel₀ _ (hB t ht j).ne').symm
    _ ≤ (R 0 * Real.exp (-(c * t))) * (z t).1 j :=
      mul_le_mul_of_nonneg_right hq (hB t ht j).le
    _ ≤ (R 0 * Real.exp (-(c * t))) * N :=
      mul_le_mul_of_nonneg_left (hBu t ht) (mul_pos hR0 (Real.exp_pos _)).le

/-- **Germinal-center competitive affinity exclusion.** For `n + 2` clones indexed by
`Fin (n + 2)` (index `0` is clone `1`, the highest-affinity clone), with `ρ_max > d_B > 0`,
`S_A > 0`, `d_A > 0`, `γ_i > 0`, `K_i > 0` and strictly decreasing affinities
(`i < j → K_j < K_i`):

1. Break-even thresholds are positive and strictly increasing with the clone index, and no
equilibrium has two distinct clones simultaneously positive.
2. Every solution with positive initial data has bounded forward trajectory, antigen
`liminf` bounded away from zero, and every lower-affinity clone goes extinct.
3. A positive single-clone equilibrium with only clone `1` present exists if and only if
`A_1^* < S_A / d_A`; it is then unique with the displayed formulas.

The source's `n ≥ 2` is encoded as `n + 2`; boundedness is `Bornology.IsBounded` of the
forward trajectory image.

Sources: S. B. Hsu, S. Hubbell and P. Waltman, "A mathematical theory for single-nutrient
competition in continuous cultures of micro-organisms", SIAM Journal on Applied Mathematics
32(2) (1977), 366–383, https://doi.org/10.1137/0132030; H. L. Smith and P. Waltman, The Theory
of the Chemostat: Dynamics of Microbial Competition, Cambridge University Press (1995),
Chapter 2, https://doi.org/10.1017/CBO9780511530043; T. B. Kepler and A. S. Perelson,
"Somatic hypermutation in B cells: an optimal control treatment", Journal of Theoretical
Biology 164(1) (1993), 37–64, https://doi.org/10.1006/jtbi.1993.1139. -/
public theorem competitive_exclusion (n : ℕ) (p : Params (n + 2))
    (hrho : p.dB < p.rhomax) (hdB : 0 < p.dB)
    (hSA : 0 < p.SA) (hdA : 0 < p.dA)
    (hgamma : ∀ i, 0 < p.gamma i)
    (hKpos : ∀ i, 0 < p.K i)
    (hKord : ∀ i j, i < j → p.K j < p.K i) :
    (∀ i, 0 < breakEven p i) ∧
    (∀ i j, i < j → breakEven p i < breakEven p j) ∧
    (∀ e, field p e = 0 → ∀ i j, 0 < e.1 i → 0 < e.1 j → i = j) ∧
    (∀ z : ℝ → State (n + 2), IsSolution p z →
      (∀ i, 0 < (z 0).1 i) → 0 < (z 0).2 →
        Bornology.IsBounded (z '' Set.Ici 0) ∧
        Filter.liminf (fun t => (z t).2) atTop > 0 ∧
        ∀ i, i ≠ 0 → Tendsto (fun t => (z t).1 i) atTop (𝓝 0)) ∧
    (field p (singleClone p) = 0 ∧
      (∀ i, i ≠ 0 → (singleClone p).1 i = 0) ∧
      (singleClone p).2 = breakEven p 0 ∧
      (singleClone p).1 0 = (p.SA - p.dA * breakEven p 0) / (p.gamma 0 * p.dB) ∧
      ((0 < (singleClone p).1 0 ∧ 0 < (singleClone p).2) ↔
        breakEven p 0 < p.SA / p.dA) ∧
      ∀ e, field p e = 0 → 0 < e.1 0 → (∀ i, i ≠ 0 → e.1 i = 0) → 0 < e.2 →
        e = singleClone p ∧ e.2 = breakEven p 0 ∧
        e.1 0 = (p.SA - p.dA * breakEven p 0) / (p.gamma 0 * p.dB)) := by
  have hgap : 0 < p.rhomax - p.dB := sub_pos.mpr hrho
  have hpos : ∀ i, 0 < breakEven p i := fun i => div_pos hdB (mul_pos (hKpos i) hgap)
  have hord : StrictMono (breakEven p) := by
    intro i j hij
    exact div_lt_div_of_pos_left hdB (mul_pos (hKpos j) hgap)
      (mul_lt_mul_of_pos_right (hKord i j hij) hgap)
  have hu : uptake p (breakEven p 0) 0 = p.dB :=
    (uptake_eq_loss p 0 hrho hdB (hKpos 0) _).mpr rfl
  have hgd : p.gamma 0 * p.dB ≠ 0 := ne_of_gt (mul_pos (hgamma 0) hdB)
  refine ⟨hpos, hord, ?_, ?_, ?_⟩
  · intro e he i j hi hj
    exact hord.injective ((antigen_of_equilibrium p e hrho hdB hKpos he i hi).symm.trans
      (antigen_of_equilibrium p e hrho hdB hKpos he j hj))
  · intro z hz hB hA
    have hAp := solution_antigen_pos p z hz hSA hA
    have hBp := solution_clones_pos p z hz (hdB.trans hrho) hKpos hAp hB
    obtain ⟨M, hM, hmass⟩ := solution_mass_bound p z hz hSA hdB hdA hgamma hAp hBp
    have hAu : ∀ t, 0 ≤ t → (z t).2 ≤ M := by
      intro t ht
      have hs : 0 ≤ ∑ i, p.gamma i * (z t).1 i :=
        Finset.sum_nonneg fun i _ => (mul_pos (hgamma i) (hBp t ht i)).le
      linarith [hmass t ht]
    have hBu : ∀ t, 0 ≤ t → ∀ i, p.gamma i * (z t).1 i ≤ M := by
      intro t ht i
      have hs := Finset.single_le_sum (fun j _ => (mul_pos (hgamma j) (hBp t ht j)).le)
        (Finset.mem_univ i)
      linarith [hmass t ht, hAp t ht]
    obtain ⟨a, ha, hAl⟩ := solution_antigen_lower p z hz (hdB.trans hrho) hSA hdA
      hgamma hKpos hAp hBp M hM hBu
    refine ⟨?_, ?_, ?_⟩
    · let N := M + ∑ i, M / p.gamma i
      have hN : 0 ≤ N := add_nonneg hM.le
        (Finset.sum_nonneg fun i _ => (div_pos hM (hgamma i)).le)
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨N, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg hN).mpr ?_, ?_⟩
      · intro i
        rw [Real.norm_eq_abs, abs_of_pos (hBp t ht i)]
        have hi : (z t).1 i ≤ M / p.gamma i :=
          (le_div_iff₀ (hgamma i)).mpr (by simpa [mul_comm] using hBu t ht i)
        have hs := Finset.single_le_sum (fun j _ => (div_pos hM (hgamma j)).le)
          (Finset.mem_univ i)
        dsimp [N]
        linarith
      · rw [Real.norm_eq_abs, abs_of_pos (hAp t ht)]
        have hs : 0 ≤ ∑ i, M / p.gamma i :=
          Finset.sum_nonneg fun i _ => (div_pos hM (hgamma i)).le
        dsimp [N]
        linarith [hAu t ht]
    · have hu : atTop.IsBoundedUnder (· ≤ ·) (fun t => (z t).2) :=
        ⟨M, (eventually_ge_atTop 0).mono fun t ht => hAu t ht⟩
      exact ha.trans_le (le_liminf_of_le hu.isCoboundedUnder_ge
        ((eventually_ge_atTop 0).mono fun t ht => hAl t ht))
    · intro i hi
      apply solution_clone_extinct p z hz i 0 (hdB.trans hrho) (hKpos i) (hKpos 0)
        (hKord 0 i (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi))) hBp a M
        (M / p.gamma 0) ha hAl hAu
      intro t ht
      exact (le_div_iff₀ (hgamma 0)).mpr (by simpa [mul_comm] using hBu t ht 0)
  · refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
    · apply Prod.ext
      · funext i
        by_cases hi : i = 0
        · subst i
          simp [field, singleClone, hu]
        · simp [field, singleClone, hi]
      · change p.SA - p.dA * breakEven p 0 -
          (∑ i, p.gamma i * uptake p (breakEven p 0) i *
            (if i = 0 then (p.SA - p.dA * breakEven p 0) / (p.gamma 0 * p.dB)
              else 0)) = 0
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hu]
        rw [mul_div_cancel₀ _ hgd]
        ring
    · intro i hi
      simp [singleClone, hi]
    · simp [singleClone]
    · simp only [singleClone, ite_true]
      rw [and_iff_left (hpos 0), div_pos_iff_of_pos_right (mul_pos (hgamma 0) hdB),
        sub_pos, lt_div_iff₀ hdA]
      rw [mul_comm]
    · intro e he h0 hrest _
      have hA := antigen_of_equilibrium p e hrho hdB hKpos he 0 h0
      have hs : ∑ i, p.gamma i * uptake p e.2 i * e.1 i =
          p.gamma 0 * p.dB * e.1 0 := by
        rw [Finset.sum_eq_single 0]
        · rw [hA, hu]
        · intro i _ hi
          rw [hrest i hi, mul_zero]
        · simp
      have hf := congrArg (fun z : State (n + 2) => z.2) he
      change p.SA - p.dA * e.2 - ∑ i, p.gamma i * uptake p e.2 i * e.1 i = 0 at hf
      rw [hs, hA] at hf
      have hB : e.1 0 = (p.SA - p.dA * breakEven p 0) / (p.gamma 0 * p.dB) := by
        apply (eq_div_iff hgd).mpr
        nlinarith [hf]
      refine ⟨?_, hA, hB⟩
      apply Prod.ext
      · funext i
        by_cases hi : i = 0
        · subst i
          simpa [singleClone] using hB
        · simpa [singleClone, hi] using hrest i hi
      · exact hA

end WantedExt.Biology.GerminalCenterAffinityExclusionWanted
