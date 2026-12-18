/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.HMM.ContextPairHMM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Dynamics.Ergodic.KingmanSigned
import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Probability.MarkovPropertyChain

/-!
# Concentration of the posterior

Almost-sure convergence of the normalized log likelihood, combined with its uniform
equicontinuity on the compact parameter set, gives concentration at its unique maximizer.

## References

* A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Corollary, part ii).
  The compactness of `B_δ` is a hypothesis here.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted

open MeasureTheory Filter Topology Set
open Cslib.Algorithms.Lean Cslib.Bioinformatics.HMM Cslib.Bioinformatics.HMM.ContextPairHMM

variable {α : Type*}

/-- The parameter set `Θ₀` of the source: the rows of `π` and the laws of `θ` have total mass
`1` (`Param.IsStochastic`), `θ` satisfies the identifiability conditions (i)–(iii)
(`Param.Identifiable`), and all coordinates of `θ` are positive (`Param.Pos`). -/
def InThetaZero [Fintype α] (θ : Param α) : Prop :=
  θ.IsStochastic ∧ θ.Identifiable ∧ θ.Pos

/-- **The law of the observed process.** For random steps `e`, random letter sequences `x`, `y`
on `(Ω, P)` and a parameter `θ`: for every `t` and every list of columns `A` of length `t`, the
event that the first `t` steps with the letters they read form `A` is measurable, and its
probability is the joint weight `θ.toHMM.alignProb A`. -/
def IsPathLaw {Ω : Type*} [MeasurableSpace Ω] (θ : Param α) (P : Measure Ω)
    (e : Ω → ℕ → PairState) (x y : Ω → ℕ → α) : Prop :=
  ∀ (t : ℕ) (A : Alignment α), A.length = t →
    MeasurableSet {ω | pathAlignment (e ω) (x ω) (y ω) t = A} ∧
      P.real {ω | pathAlignment (e ω) (x ω) (y ω) t = A} = θ.toHMM.alignProb A

/-- A family `β ↦ θb β` of parameters whose coordinates `π s t`, `f a`, `g b`, `h a b` and
`h̃ (a, b | c, d)` are continuous functions of `β`. -/
structure ContinuousParam {B : Type*} [TopologicalSpace B] (θb : B → Param α) : Prop where
  /-- Each transition coordinate is continuous. -/
  trans : ∀ s t, Continuous fun β => (θb β).trans s t
  /-- Each coordinate of `f` is continuous. -/
  f : ∀ a, Continuous fun β => (θb β).f a
  /-- Each coordinate of `g` is continuous. -/
  g : ∀ b, Continuous fun β => (θb β).g b
  /-- Each coordinate of `h` is continuous. -/
  h : ∀ a b, Continuous fun β => (θb β).h a b
  /-- Each coordinate of `h̃` is continuous. -/
  hCtx : ∀ a b c d, Continuous fun β => (θb β).hCtx a b c d

open ProbabilityTheory
open MathlibExt.Probability.MarkovChainPath (shiftPath measurable_shiftPath pathFiltration)
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure markovLiftKernel)
open scoped ENNReal

section FinitePaths

variable {S : Type*} [MeasurableSpace S]

private lemma path_measure_ext {μ ν : Measure (ℕ → S)} [IsFiniteMeasure μ]
    (h : ∀ n, μ.map (Preorder.frestrictLe n) = ν.map (Preorder.frestrictLe n)) : μ = ν := by
  have hp : IsProjectiveMeasureFamily (α := fun _ : ℕ => S)
      (fun I => μ.map I.restrict) := by
    intro I J hJI
    rw [Measure.map_map (Finset.measurable_restrict₂ hJI) I.measurable_restrict,
      Finset.restrict₂_comp_restrict]
  refine (show IsProjectiveLimit μ (fun I => μ.map I.restrict) from fun _ => rfl).unique ?_
  exact (isProjectiveLimit_nat_iff hp ν).mpr fun n => (h n).symm

variable [Fintype S] [MeasurableSingletonClass S]

private noncomputable def discreteLaw (p : S → ℝ) : Measure S :=
  ∑ s, ENNReal.ofReal (p s) • Measure.dirac s

private lemma discreteLaw_singleton (p : S → ℝ) (s : S) :
    discreteLaw p {s} = ENNReal.ofReal (p s) := by
  classical
  simp [discreteLaw, Pi.single_apply, mul_ite]

omit [MeasurableSingletonClass S] in
private lemma discreteLaw_prob {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) :
    IsProbabilityMeasure (discreteLaw p) := by
  constructor
  have hsum : ∑ s, ENNReal.ofReal (p s) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hp s), hs, ENNReal.ofReal_one]
  simpa [discreteLaw, smul_eq_mul] using hsum

private noncomputable def columnKernel (k : S → S → ℝ) : Kernel S S :=
  Kernel.ofFunOfCountable (fun s => discreteLaw (k s))

private lemma columnKernel_markov {k : S → S → ℝ} (hk : ∀ s c, 0 ≤ k s c)
    (hs : ∀ s, ∑ c, k s c = 1) : IsMarkovKernel (columnKernel k) :=
  ⟨fun s => discreteLaw_prob (hk s) (hs s)⟩

private lemma path_apply {κ : Kernel S S} [IsMarkovKernel κ] (μ : Measure S)
    (A : Set (ℕ → S)) (hA : MeasurableSet A) :
    markovChainMeasure κ μ A =
      ∑ s, markovChainMeasure κ (Measure.dirac s) A * μ {s} := by
  let e := MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S)
  let K := Kernel.traj (X := fun _ : ℕ => S) (markovLiftKernel κ) 0
  change (Kernel.trajMeasure (X := fun _ : ℕ => S) μ (markovLiftKernel κ)) A = _
  rw [Kernel.trajMeasure, Measure.bind_apply hA K.measurable.aemeasurable,
    lintegral_map (K.measurable_coe hA) e.symm.measurable, lintegral_fintype]
  refine Finset.sum_congr rfl fun s _ => congrArg (fun v => v * μ {s}) ?_
  change K (e.symm s) A = Kernel.trajMeasure (Measure.dirac s) (markovLiftKernel κ) A
  rw [Kernel.trajMeasure, Measure.map_dirac' e.symm.measurable,
    Measure.dirac_bind K.measurable]

omit [Fintype S] in
private lemma path_pair {κ : Kernel S S} [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ)
    (s : (i : Finset.Iic n) → S) (c : S) :
    markovChainMeasure κ μ {ω | Preorder.frestrictLe n ω = s ∧ ω (n + 1) = c} =
      markovChainMeasure κ μ {ω | Preorder.frestrictLe n ω = s} *
        κ (s ⟨n, Finset.mem_Iic.mpr le_rfl⟩) {c} := by
  let M := markovChainMeasure κ μ
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => S) (μ₀ := μ) (κ := markovLiftKernel κ) (a := n)
  have he := congrArg (fun m : Measure (((i : Finset.Iic n) → S) × S) =>
    m ({s} ×ˢ {c})) h
  change (M.map (Preorder.frestrictLe n) ⊗ₘ markovLiftKernel κ n) ({s} ×ˢ {c}) =
    M.map (fun ω => (Preorder.frestrictLe n ω, ω (n + 1))) ({s} ×ˢ {c}) at he
  rw [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    Measure.map_apply (by fun_prop)
      ((measurableSet_singleton s).prod (measurableSet_singleton c))] at he
  have hleft : (fun ω : ℕ → S => (Preorder.frestrictLe n ω, ω (n + 1))) ⁻¹' ({s} ×ˢ {c}) =
      {ω | Preorder.frestrictLe n ω = s ∧ ω (n + 1) = c} := by ext ω; rfl
  have hright : (Preorder.frestrictLe n (π := fun _ : ℕ => S)) ⁻¹' {s} =
      {ω | Preorder.frestrictLe n ω = s} := by ext ω; rfl
  rw [hleft, hright, mul_comm] at he
  exact he.symm

omit [Fintype S] in
private lemma path_one {κ : Kernel S S} [IsMarkovKernel κ] (s : S) [Countable S] :
    (markovChainMeasure κ (Measure.dirac s)).map (fun ω => ω 1) = κ s := by
  apply Measure.ext_of_singleton
  intro c
  let M := markovChainMeasure κ (Measure.dirac s)
  let A : Set (ℕ → S) := {ω | Preorder.frestrictLe 0 ω = fun _ => s}
  let B : Set (ℕ → S) := (fun ω => ω 1) ⁻¹' {c}
  have hA : A = (fun ω : ℕ → S => ω 0) ⁻¹' {s} := by
    ext ω
    change (Preorder.frestrictLe 0 ω = fun _ => s) ↔ ω 0 = s
    constructor
    · exact fun h => congrFun h ⟨0, Finset.mem_Iic.mpr le_rfl⟩
    · intro h
      funext i
      have hi : (i : ℕ) = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.2)
      exact (congrArg ω hi).trans h
  have hAm : MeasurableSet A := hA ▸ (measurable_pi_apply 0) (measurableSet_singleton s)
  have hA1 : M A = 1 := by
    rw [hA, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _)]
    simp [M, MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure_initial_distribution]
  have hAr : M.restrict A = M := Measure.restrict_eq_self_of_ae_mem
    ((ae_mem_iff_measure_eq hAm.nullMeasurableSet).mpr (by rw [measure_univ]; exact hA1))
  have hB : MeasurableSet B := (measurable_pi_apply 1) (measurableSet_singleton c)
  have h := path_pair (κ := κ) (Measure.dirac s) 0 (fun _ => s) c
  change M (A ∩ B) = M A * κ s {c} at h
  rw [inter_comm A B, ← Measure.restrict_apply hB, hAr, hA1, one_mul] at h
  exact (Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton c)).trans h

variable [Nonempty S] [StandardBorelSpace S]

omit [Fintype S] in
private lemma shift_apply [Countable S] {κ : Kernel S S} [IsMarkovKernel κ]
    (μ : Measure S) [IsFiniteMeasure μ] (n : ℕ)
    (A V : Set (ℕ → S)) (hA : @MeasurableSet _ (pathFiltration S n) A)
    (hV : MeasurableSet V) :
    markovChainMeasure κ μ (A ∩ shiftPath n ⁻¹' V) =
      ∫⁻ ω in A, markovChainMeasure κ (Measure.dirac (ω n)) V
        ∂markovChainMeasure κ μ := by
  let Y := V.indicator (1 : (ℕ → S) → ℝ)
  have hY : Measurable Y := measurable_const.indicator hV
  have hy (ω : ℕ → S) : |Y ω| ≤ 1 := by
    by_cases hh : ω ∈ V <;> simp [Y, hh]
  have h := MathlibExt.Probability.MarkovPropertyChain.markov_setIntegral_shift
    S μ κ Y hY ⟨1, hy⟩ n A hA
  have hVp := (measurable_shiftPath n) hV
  let M := markovChainMeasure κ μ
  have hleft : (∫ ω in A, (Y ∘ shiftPath n) ω ∂M) =
      M.real (A ∩ shiftPath n ⁻¹' V) := by
    rw [show Y ∘ shiftPath n = (shiftPath n ⁻¹' V).indicator (1 : (ℕ → S) → ℝ) from
      funext fun ω => (Set.indicator_comp_right (shiftPath n) (x := ω)).symm]
    rw [integral_indicator_one hVp, Measure.real, Measure.restrict_apply hVp, inter_comm]
    rfl
  have hright (ω : ℕ → S) :
      MathlibExt.Probability.MarkovChainPath.markovExpectation S κ Y (ω n) =
        (markovChainMeasure κ (Measure.dirac (ω n))).real V := integral_indicator_one hV
  change (∫ ω in A, (Y ∘ shiftPath n) ω ∂M) =
    ∫ ω in A, MathlibExt.Probability.MarkovChainPath.markovExpectation S κ Y (ω n) ∂M at h
  rw [hleft] at h
  simp_rw [hright] at h
  have hf : Measurable (fun s : S => (markovChainMeasure κ (Measure.dirac s)).real V) :=
    measurable_of_countable _
  have hi : Integrable (fun ω : ℕ → S => (markovChainMeasure κ (Measure.dirac (ω n))).real V)
      (M.restrict A) := by
    apply Integrable.of_bound (hf.comp (measurable_pi_apply n)).aestronglyMeasurable 1
    filter_upwards [] with ω
    change ‖(markovChainMeasure κ (Measure.dirac (ω n))).real V‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [← ofReal_measureReal (μ := M) (s := A ∩ shiftPath n ⁻¹' V), h,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => measureReal_nonneg)]
  congr 1
  funext ω
  exact ofReal_measureReal

omit [Fintype S] in
private lemma path_map_shift_one [Finite S] {κ : Kernel S S} [IsMarkovKernel κ] (μ : Measure S)
    [IsFiniteMeasure μ] :
    (markovChainMeasure κ μ).map (shiftPath 1) = markovChainMeasure κ (μ.bind κ) := by
  let := Fintype.ofFinite S
  ext A hA
  rw [Measure.map_apply (measurable_shiftPath 1) hA, ← univ_inter (shiftPath 1 ⁻¹' A),
    shift_apply μ 1 univ A MeasurableSet.univ hA, Measure.restrict_univ]
  let f : S → ℝ≥0∞ := fun s => markovChainMeasure κ (Measure.dirac s) A
  change (∫⁻ ω, f (ω 1) ∂markovChainMeasure κ μ) = _
  rw [← lintegral_map (measurable_of_countable f) (measurable_pi_apply 1), lintegral_fintype,
    path_apply _ A hA]
  refine Finset.sum_congr rfl fun s _ => congrArg (fun c => f s * c) ?_
  rw [Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _),
    path_apply _ _ ((measurable_pi_apply 1) (measurableSet_singleton _)),
    Measure.bind_apply (measurableSet_singleton _) κ.measurable.aemeasurable,
    lintegral_fintype]
  refine Finset.sum_congr rfl fun r _ => congrArg (fun c => c * μ {r}) ?_
  rw [← path_one (κ := κ) r, Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _)]

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
  [StandardBorelSpace S] in
private lemma shiftPath_iterate (n : ℕ) :
    (shiftPath (S := S) 1)^[n] = shiftPath n := by
  induction n with
  | zero => funext ω k; simp [shiftPath]
  | succ n ih =>
    funext ω k
    rw [Function.iterate_succ_apply', ih]
    simp [shiftPath, Nat.add_assoc]

private lemma finite_chain_ergodic {k : S → S → ℝ} (hk : ∀ s c, 0 < k s c)
    (hrow : ∀ s, ∑ c, k s c = 1) {π : S → ℝ}
    (hπ₀ : ∀ s, 0 ≤ π s) (hπ₁ : ∑ s, π s = 1) (hπ : ∀ c, ∑ s, π s * k s c = π c) :
    @Ergodic (ℕ → S) _ (shiftPath 1)
      (letI := columnKernel_markov (fun s c => (hk s c).le) hrow
       markovChainMeasure (columnKernel k) (discreteLaw π)) := by
  classical
  let κ := columnKernel k
  let : IsMarkovKernel κ := columnKernel_markov (fun s c => (hk s c).le) hrow
  let μ := discreteLaw π
  let : IsProbabilityMeasure μ := discreteLaw_prob hπ₀ hπ₁
  let M := markovChainMeasure κ μ
  have κ_apply (s c : S) : κ s {c} = ENNReal.ofReal (k s c) := discreteLaw_singleton _ _
  have hbind : μ.bind κ = μ := by
    apply Measure.ext_of_singleton
    intro c
    rw [Measure.bind_apply (measurableSet_singleton _) κ.measurable.aemeasurable,
      lintegral_fintype]
    rw [discreteLaw_singleton]
    calc
      _ = ∑ s, ENNReal.ofReal (π s * k s c) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [κ_apply, show μ {s} = ENNReal.ofReal (π s) from discreteLaw_singleton π s,
          ENNReal.ofReal_mul (hπ₀ s), mul_comm]
      _ = ENNReal.ofReal (π c) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg (hπ₀ s) (hk s c).le), hπ]
  have hpres : MeasurePreserving (shiftPath 1) M M :=
    ⟨measurable_shiftPath 1, (path_map_shift_one μ).trans (congrArg _ hbind)⟩
  apply Ergodic.of_preimage_eq hpres
  intro V hV hinv
  have hinvN (n : ℕ) : shiftPath n ⁻¹' V = V := by
    rw [← shiftPath_iterate]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ', Set.preimage_comp, hinv, ih]
  let f : S → ℝ := fun s => (markovChainMeasure κ (Measure.dirac s)).real V
  have hharm (s : S) : f s = ∑ c, f c * k s c := by
    have h : markovChainMeasure κ (Measure.dirac s) V =
        markovChainMeasure κ (κ s) V := by
      calc
        _ = (markovChainMeasure κ (Measure.dirac s)).map (shiftPath 1) V := by
          rw [Measure.map_apply (measurable_shiftPath 1) hV, hinv]
        _ = _ := by rw [path_map_shift_one, Measure.dirac_bind κ.measurable]
    change (markovChainMeasure κ (Measure.dirac s) V).toReal = _
    rw [h, path_apply _ V hV, ENNReal.toReal_sum (by finiteness)]
    simp only [ENNReal.toReal_mul, κ_apply, ENNReal.toReal_ofReal (le_of_lt (hk _ _)), f,
      Measure.real]
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hf (c : S) : f c = f s := by
    have hz : ∑ r, (f s - f r) * k s r = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, mul_one]
      rw [← hharm s, sub_self]
    have hr := (Finset.sum_eq_zero_iff_of_nonneg
      (fun r hr => mul_nonneg (sub_nonneg.mpr (hs r hr)) (hk s r).le)).mp hz c (Finset.mem_univ c)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right (hk s c).ne')).symm
  have hpoint (c : S) :
      markovChainMeasure κ (Measure.dirac c) V = ENNReal.ofReal (f s) := by
    rw [← hf c]
    exact (ofReal_measureReal (μ := markovChainMeasure κ (Measure.dirac c))).symm
  have restricted (n : ℕ) (A : Set (ℕ → S))
      (hA : @MeasurableSet _ (pathFiltration S n) A) :
      M (A ∩ V) = ENNReal.ofReal (f s) * M A := by
    calc
      M (A ∩ V) = M (A ∩ shiftPath n ⁻¹' V) := by rw [hinvN n]
      _ = _ := by
        rw [shift_apply μ n A V hA hV]
        simp_rw [hpoint, lintegral_const, Measure.restrict_apply_univ]
        rfl
  have hM : M.restrict V = ENNReal.ofReal (f s) • M := by
    apply path_measure_ext
    intro n
    ext A hA
    have hmeas : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => S) n) := by fun_prop
    rw [Measure.map_apply hmeas hA, Measure.map_apply hmeas hA,
      Measure.restrict_apply (hmeas hA), smul_apply]
    apply restricted n
    have hf : Measurable[pathFiltration S n, _] (Preorder.frestrictLe n :
        (ℕ → S) → ((i : Finset.Iic n) → S)) := by
      rw [measurable_iff_comap_le]
      change MeasurableSpace.comap (fun (ω : ℕ → S) (i : Finset.Iic n) => ω i) _ ≤ _
      rw [MeasurableSpace.comap_process_pi]
      refine iSup_le fun i => ?_
      exact le_iSup₂
        (f := fun (j : ℕ) (_ : j ≤ n) => MeasurableSpace.comap (fun ω : ℕ → S => ω j) _)
        (i : ℕ) (Finset.mem_Iic.mp i.2)
    exact hf hA
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hf0 : ENNReal.ofReal (f s) = 0
  · right
    have h0 := congrArg (fun m : Measure (ℕ → S) => m univ) hM
    simpa [hf0, ae_iff] using h0
  · left
    have h0 := congrArg (fun m : Measure (ℕ → S) => m Vᶜ) hM
    rw [Measure.restrict_apply hV.compl, compl_inter_self, measure_empty, smul_apply] at h0
    exact ae_iff.mpr ((mul_eq_zero.mp h0.symm).resolve_left hf0)

end FinitePaths

section Columns

private abbrev Column (α : Type*) := {c : Option α × Option α // c ≠ (none, none)}

private noncomputable instance [Fintype α] : Fintype (Column α) :=
  Fintype.ofFinite _

private instance : MeasurableSpace (Column α) := ⊤

private instance : DiscreteMeasurableSpace (Column α) := ⟨fun _ => trivial⟩

private def matchColumn (a b : α) : Column α := ⟨(some a, some b), by simp⟩

private def xColumn (a : α) : Column α := ⟨(some a, none), by simp⟩

private def yColumn (b : α) : Column α := ⟨(none, some b), by simp⟩

private noncomputable abbrev columnWeight (θ : Param α) (p : Option (Option α × Option α))
    (c : Column α) :=
  θ.toHMM.toAutomaton.weight p c.val

private lemma columnWeight_pos {θ : Param α} (hθ : θ.Pos) (p : Option (Option α × Option α))
    (c : Column α) : 0 < columnWeight θ p c := by
  have hp := hθ.toHMM
  obtain ⟨⟨a, b⟩, hc⟩ := c
  rcases a with _ | a <;> rcases b with _ | b
  · exact (hc rfl).elim
  all_goals
    rcases p with _ | ⟨_ | a', _ | b'⟩ <;>
      exact mul_pos (by first | exact hp.start _ | exact hp.trans _ _)
      (by first | exact hp.emitM _ _ | exact hp.emitCtx _ _ _ _ |
        exact hp.emitX _ | exact hp.emitY _)

private lemma columnWeight_sum [Fintype α] {θ : Param α} (hs : θ.IsStochastic)
    (hp : θ.Pos) (p : Option (Option α × Option α)) : ∑ c, columnWeight θ p c = 1 := by
  classical
  let w := θ.toHMM.toAutomaton.weight p
  have hall : ∑ c : Column α, w c.val = ∑ c, w c := by
    let valid : Finset (Option α × Option α) := Finset.univ.filter (· ≠ (none, none))
    calc
      _ = ∑ c ∈ valid, w c := by
        apply Finset.sum_bij (fun c _ => c.val)
        · exact fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩
        · exact fun _ _ _ _ h => Subtype.ext h
        · intro c hc
          exact ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩
        · intros
          rfl
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro c _ hc
        have hcc : c = (none, none) := not_not.mp fun h =>
          hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hcc, w, ContextPairHMM.toAutomaton, ContextPairHMM.emit]
  have hm : ∑ a, ∑ b, θ.toHMM.matchEmit p a b = 1 := by
    rcases p with _ | ⟨_ | c, _ | d⟩ <;> first | exact hs.h_sum | exact hs.hCtx_sum c d
  have hstep : θ.toHMM.stepWeight p .M + θ.toHMM.stepWeight p .X +
      θ.toHMM.stepWeight p .Y = 1 := by
    cases p with
    | none =>
      have hn : PairState.treeTotal θ.trans ≠ 0 := by
        intro hz
        have k := PairState.stationaryDist_pos hp.trans .M
        simp [PairState.stationaryDist, hz] at k
      exact PairState.stationaryDist_sum hn
    | some c => exact hs.trans_sum _
  change ∑ c : Column α, w c.val = 1
  rw [hall, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, w, ContextPairHMM.toAutomaton, ContextPairHMM.emit, colState,
    mul_zero, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  change θ.toHMM.stepWeight p .X * (∑ a, θ.f a) +
    (θ.toHMM.stepWeight p .Y * (∑ b, θ.g b) +
      θ.toHMM.stepWeight p .M * (∑ a, ∑ b, θ.toHMM.matchEmit p a b)) = 1
  rw [hs.g_sum, hs.f_sum, hm]
  linarith

private lemma weight_subset_le_one [Fintype α] {θ : Param α} (hs : θ.IsStochastic)
    (hp : θ.Pos) (p : Option (Option α × Option α)) (s : Finset (Column α)) :
    ∑ c ∈ s, columnWeight θ p c ≤ 1 := by
  rw [← columnWeight_sum hs hp p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ =>
    (columnWeight_pos hp p c).le

private lemma sumDP_le_one [Fintype α] {θ : Param α} (hs : θ.IsStochastic) (hp : θ.Pos)
    (p : Option (Option α × Option α)) (xs ys : List α) :
    θ.toHMM.toAutomaton.sumDP p xs ys ≤ 1 := by
  classical
  match xs, ys with
  | [], [] => simp [AlignmentAutomaton.sumDP_nil_nil, ContextPairHMM.toAutomaton]
  | a :: xs, [] =>
    rw [AlignmentAutomaton.sumDP_cons_nil]
    exact (mul_le_of_le_one_right (columnWeight_pos hp p (xColumn a)).le
      (sumDP_le_one hs hp _ xs [])).trans
      (by simpa using weight_subset_le_one hs hp p {xColumn a})
  | [], b :: ys =>
    rw [AlignmentAutomaton.sumDP_nil_cons]
    exact (mul_le_of_le_one_right (columnWeight_pos hp p (yColumn b)).le
      (sumDP_le_one hs hp _ [] ys)).trans
      (by simpa using weight_subset_le_one hs hp p {yColumn b})
  | a :: xs, b :: ys =>
    rw [AlignmentAutomaton.sumDP_cons_cons]
    refine (add_le_add (add_le_add (mul_le_of_le_one_right
      (columnWeight_pos hp p (matchColumn a b)).le (sumDP_le_one hs hp _ xs ys))
      (mul_le_of_le_one_right (columnWeight_pos hp p (xColumn a)).le
        (sumDP_le_one hs hp _ xs (b :: ys))))
      (mul_le_of_le_one_right (columnWeight_pos hp p (yColumn b)).le
        (sumDP_le_one hs hp _ (a :: xs) ys))).trans ?_
    have hsum := weight_subset_le_one hs hp p {matchColumn a b, xColumn a, yColumn b}
    have hmx : matchColumn a b ≠ xColumn a := by simp [matchColumn, xColumn]
    have hmy : matchColumn a b ≠ yColumn b := by simp [matchColumn, yColumn]
    have hxy : xColumn a ≠ yColumn b := by simp [xColumn, yColumn]
    simpa [hmx, hmy, hxy, add_assoc] using hsum
termination_by xs.length + ys.length

private def pathColumns {Ω : Type*} (e : Ω → ℕ → PairState) (x y : Ω → ℕ → α)
    (ω : Ω) (i : ℕ) : Column α :=
  ⟨pathColumn (e ω) (x ω) (y ω) i, pathColumn_ne (e ω) (x ω) (y ω) i⟩

private def columnPrefix (t : ℕ) (z : ℕ → Column α) : Alignment α :=
  (List.range t).map (fun i => (z i).val)

private lemma prefix_succ (n : ℕ) (z : ℕ → Column α) :
    columnPrefix (n + 1) z = columnPrefix n z ++ [(z n).val] := by
  simp [columnPrefix, List.range_succ]

private lemma prefix_ofFn (t : ℕ) (z : ℕ → Column α) :
    columnPrefix t z = List.ofFn (fun i : Fin t => (z i).val) := by
  apply List.ext_getElem <;> simp [columnPrefix]

private lemma prefix_measurable [Finite α] (t : ℕ) (A : Alignment α) :
    MeasurableSet {z : ℕ → Column α | columnPrefix t z = A} := by
  classical
  let : MeasurableSpace (Alignment α) := ⊤
  let : DiscreteMeasurableSpace (Alignment α) := ⟨fun _ => trivial⟩
  have hm : Measurable (fun z : ℕ → Column α => columnPrefix t z) := by
    let f (s : Fin t → Column α) := List.ofFn (fun i => (s i).val)
    have hf : Measurable f := measurable_of_countable f
    have hz : Measurable (fun z : ℕ → Column α => fun i : Fin t => z i) :=
      Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
    convert hf.comp hz using 1
    funext z
    exact prefix_ofFn t z
  exact hm (measurableSet_singleton A)

private lemma prefix_history (n : ℕ) (z : ℕ → Column α) (s : (i : Finset.Iic n) → Column α) :
    columnPrefix (n + 1) z = List.ofFn (fun i : Fin (n + 1) =>
        (s ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩).val) ↔
      Preorder.frestrictLe n z = s := by
  rw [prefix_ofFn, List.ofFn_inj]
  constructor
  · intro h
    funext i
    have hi : (i : ℕ) < n + 1 := Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)
    exact Subtype.ext (congrFun h ⟨i, hi⟩)
  · intro h
    funext i
    exact congrArg Subtype.val (congrFun h ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩)

private lemma pathColumns_measurable [Finite α] {Ω : Type*} [MeasurableSpace Ω]
    {θ : Param α} {P : Measure Ω}
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α} (hlaw : IsPathLaw θ P e x y) :
    Measurable (pathColumns e x y) := by
  apply Measurable.of_eval
  intro i
  apply measurable_to_countable'
  intro c
  let A := {A : Alignment α | A.length = i + 1 ∧ A[i]? = some c.val}
  have hset : (fun ω => pathColumns e x y ω i) ⁻¹' {c} =
      ⋃ a : A, {ω | pathAlignment (e ω) (x ω) (y ω) (i + 1) = a.val} := by
    ext ω
    have hget : (pathAlignment (e ω) (x ω) (y ω) (i + 1))[i]? =
        some (pathColumns e x y ω i).val := by simp [pathAlignment, pathColumns]
    constructor
    · intro h
      have he : pathColumns e x y ω i = c := h
      exact mem_iUnion.mpr ⟨⟨_, length_pathAlignment ..,
        hget.trans (congrArg (fun c : Column α => some c.val) he)⟩, rfl⟩
    · intro h
      obtain ⟨⟨L, _, hL⟩, hω⟩ := mem_iUnion.mp h
      change pathAlignment (e ω) (x ω) (y ω) (i + 1) = L at hω
      change pathColumns e x y ω i = c
      apply Subtype.ext
      exact Option.some.inj (hget.symm.trans (hω ▸ hL))
  rw [hset]
  exact MeasurableSet.iUnion fun a => (hlaw _ _ a.property.1).1

private lemma prefix_fiber (n : ℕ) (z : ℕ → Column α) :
    {ω : ℕ → Column α | columnPrefix (n + 1) ω = columnPrefix (n + 1) z} =
      {ω | Preorder.frestrictLe n ω = Preorder.frestrictLe n z} := by
  ext ω
  change columnPrefix (n + 1) ω = columnPrefix (n + 1) z ↔ Preorder.frestrictLe n ω = _
  rw [prefix_ofFn (n + 1) z]
  exact prefix_history n ω (Preorder.frestrictLe n z)

private lemma prefix_fiber_succ (n : ℕ) (z : ℕ → Column α) :
    {ω : ℕ → Column α | columnPrefix (n + 2) ω = columnPrefix (n + 2) z} =
      {ω | Preorder.frestrictLe n ω = Preorder.frestrictLe n z ∧ ω (n + 1) = z (n + 1)} := by
  ext ω
  have heq := congrArg (fun A : Set (ℕ → Column α) => ω ∈ A) (prefix_fiber n z)
  change (columnPrefix (n + 1) ω = columnPrefix (n + 1) z) =
    (Preorder.frestrictLe n ω = Preorder.frestrictLe n z) at heq
  change columnPrefix (n + 2) ω = columnPrefix (n + 2) z ↔
    Preorder.frestrictLe n ω = Preorder.frestrictLe n z ∧ ω (n + 1) = z (n + 1)
  rw [prefix_succ (n + 1) ω, prefix_succ (n + 1) z, List.append_eq_append_iff_of_size_eq_left]
  · simp only [heq, List.cons.injEq, and_true, Subtype.coe_inj]
  · simp [columnPrefix]

private lemma weight_append_last (θ : Param α) (n : ℕ) (z : ℕ → Column α) :
    θ.toHMM.alignProb (columnPrefix (n + 2) z) =
      θ.toHMM.alignProb (columnPrefix (n + 1) z) *
        columnWeight θ (some (z n).val) (z (n + 1)) := by
  rw [prefix_succ (n + 1) z, ContextPairHMM.alignProb, ContextPairHMM.alignWeight_append]
  have hlast : (columnPrefix (n + 1) z).foldl θ.toHMM.toAutomaton.next none = some (z n).val := by
    rw [prefix_succ n z, List.foldl_append]
    rfl
  rw [hlast]
  change _ * (columnWeight θ (some (z n).val) (z (n + 1)) * 1) = _
  rw [mul_one]
  rfl

private lemma canonical_prefix [Fintype α] [Nonempty (Column α)] {θ : Param α}
    (hs : θ.IsStochastic) (hp : θ.Pos) (n : ℕ) (z : ℕ → Column α) :
    let k := fun s : Column α => columnWeight θ (some s.val)
    let μ := discreteLaw (columnWeight θ none)
    let := columnKernel_markov (fun s c => (columnWeight_pos hp (some s.val) c).le)
      (fun s => columnWeight_sum hs hp (some s.val))
    markovChainMeasure (columnKernel k) μ {ω | columnPrefix (n + 1) ω = columnPrefix (n + 1) z} =
      ENNReal.ofReal (θ.toHMM.alignProb (columnPrefix (n + 1) z)) := by
  dsimp only
  let k := fun s : Column α => columnWeight θ (some s.val)
  let κ := columnKernel k
  let : IsMarkovKernel κ := columnKernel_markov
    (fun s c => (columnWeight_pos hp (some s.val) c).le)
    (fun s => columnWeight_sum hs hp (some s.val))
  let μ := discreteLaw (columnWeight θ none)
  let : IsProbabilityMeasure μ :=
    discreteLaw_prob (fun c => (columnWeight_pos hp none c).le) (columnWeight_sum hs hp none)
  change markovChainMeasure κ μ {ω | columnPrefix (n + 1) ω = columnPrefix (n + 1) z} = _
  induction n with
  | zero =>
    have heq : {ω : ℕ → Column α | columnPrefix (0 + 1) ω = columnPrefix (0 + 1) z} =
        (fun ω : ℕ → Column α => ω 0) ⁻¹' {z 0} := by
      ext ω
      simp [columnPrefix, Subtype.coe_inj]
    rw [heq, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure_initial_distribution,
      discreteLaw_singleton]
    change ENNReal.ofReal (columnWeight θ none (z 0)) =
      ENNReal.ofReal (columnWeight θ none (z 0) * 1)
    rw [mul_one]
  | succ n ih =>
    rw [prefix_fiber_succ, path_pair μ n (Preorder.frestrictLe n z) (z (n + 1))]
    rw [show {ω : ℕ → Column α | Preorder.frestrictLe n ω = Preorder.frestrictLe n z} =
      {ω | columnPrefix (n + 1) ω = columnPrefix (n + 1) z} from (prefix_fiber n z).symm, ih,
      weight_append_last]
    change ENNReal.ofReal _ * discreteLaw (k (z n)) {z (n + 1)} = _
    rw [discreteLaw_singleton]
    have hnn : 0 ≤ θ.toHMM.alignProb (columnPrefix (n + 1) z) :=
      ContextPairHMM.alignWeight_nonneg hp.toHMM.nonneg _ _
    exact (ENNReal.ofReal_mul hnn).symm

private lemma observed_path_measure [Fintype α] [Nonempty (Column α)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Param α} (hs : θ.IsStochastic) (hp : θ.Pos)
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α} (hlaw : IsPathLaw θ P e x y) :
    let k := fun s : Column α => columnWeight θ (some s.val)
    let μ := discreteLaw (columnWeight θ none)
    let := columnKernel_markov (fun s c => (columnWeight_pos hp (some s.val) c).le)
      (fun s => columnWeight_sum hs hp (some s.val))
    P.map (pathColumns e x y) = markovChainMeasure (columnKernel k) μ := by
  dsimp only
  have hmeas := pathColumns_measurable hlaw
  let : IsProbabilityMeasure (P.map (pathColumns e x y)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  apply path_measure_ext
  intro n
  apply Measure.ext_of_singleton
  intro s
  let z : ℕ → Column α := fun i =>
    if hi : i ≤ n then s ⟨i, Finset.mem_Iic.mpr hi⟩ else s ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  have hz : Preorder.frestrictLe n z = s := by
    funext i
    simp [z, Preorder.frestrictLe, Finset.mem_Iic.mp i.2]
  rw [← hz, Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have heq : (Preorder.frestrictLe n (π := fun _ : ℕ => Column α)) ⁻¹'
      {Preorder.frestrictLe n z} =
      {ω | Preorder.frestrictLe n ω = Preorder.frestrictLe n z} := by ext ω; rfl
  rw [heq, ← prefix_fiber, canonical_prefix hs hp, Measure.map_apply hmeas (prefix_measurable _ _)]
  have h := (hlaw (n + 1) (columnPrefix (n + 1) z) (by simp [columnPrefix])).2
  rw [← ofReal_measureReal (μ := P)]
  exact congrArg ENNReal.ofReal h

private lemma prefix_add (m n : ℕ) (z : ℕ → Column α) :
    columnPrefix (m + n) z = columnPrefix m z ++ columnPrefix n (shiftPath m z) := by
  simp [columnPrefix, List.range_add, List.map_append, List.map_map, shiftPath, Function.comp_def]

private noncomputable def criterionPrefix (θ : Param α) (n : ℕ) (z : ℕ → Column α) : ℝ :=
  θ.criterion ((columnPrefix n z).filterMap Prod.fst) ((columnPrefix n z).filterMap Prod.snd)

private lemma criterionPrefix_measurable [Finite α] (θ : Param α) (n : ℕ) :
    Measurable (criterionPrefix θ n) := by
  let f (s : Fin n → Column α) : ℝ :=
    θ.criterion ((List.ofFn fun i => (s i).val).filterMap Prod.fst)
      ((List.ofFn fun i => (s i).val).filterMap Prod.snd)
  have hz : Measurable (fun z : ℕ → Column α => fun i : Fin n => z i) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  have h := (measurable_of_countable f).comp hz
  convert h using 1
  funext z
  simp [criterionPrefix, f, prefix_ofFn]

private noncomputable def negCriterion (θ : Param α) (δ : ℝ) (t : ℕ) (z : ℕ → Column α) : ℝ :=
  if t = 0 then 0 else -criterionPrefix θ t z - 2 * Real.log δ

private lemma negCriterion_subadditive [Fintype α] {θ : Param α} {δ : ℝ}
    (hδ : 0 < δ) (hθ : θ.Ge δ) (hs : θ.IsStochastic) (m n : ℕ) (z : ℕ → Column α) :
    negCriterion θ δ (m + n) z ≤ negCriterion θ δ m z + negCriterion θ δ n (shiftPath m z) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [← shiftPath_iterate (S := Column α) 0]
    simp [negCriterion]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [negCriterion]
  have hmn : m + n ≠ 0 := by omega
  simp only [negCriterion, ite_eq_right hm, ite_eq_right hn, ite_eq_right hmn,
    criterionPrefix, prefix_add m n, List.filterMap_append]
  linarith [Param.criterion_append_ge hδ hθ hs
    ((columnPrefix m z).filterMap Prod.fst) ((columnPrefix m z).filterMap Prod.snd)
    ((columnPrefix n (shiftPath m z)).filterMap Prod.fst)
    ((columnPrefix n (shiftPath m z)).filterMap Prod.snd)]

private lemma negCriterion_nonneg [Fintype α] {θ : Param α} {δ : ℝ} (hδ : 0 < δ)
    (hθ : θ.Ge δ) (hs : θ.IsStochastic) (t : ℕ) (z : ℕ → Column α) :
    0 ≤ negCriterion θ δ t z := by
  have hp := hθ.pos hδ
  have hδ' : δ ≤ 1 := by
    linarith [hs.trans_sum PairState.M, hθ.trans PairState.M PairState.M,
      hp.trans PairState.M PairState.X, hp.trans PairState.M PairState.Y]
  have hle : criterionPrefix θ t z ≤ 0 := Real.log_nonpos
    (Param.likelihood_pos hp _ _).le (sumDP_le_one hs hp none _ _)
  unfold negCriterion
  split
  · exact le_rfl
  · linarith [Real.log_nonpos hδ.le hδ']

private lemma negCriterion_bound [Fintype α] [Nonempty (Column α)]
    {θ : Param α} {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) (hs : θ.IsStochastic) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t z, negCriterion θ δ t z ≤ t * C := by
  classical
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c : Column α => negCriterion θ δ 1 (fun _ => c)) Finset.univ_nonempty
  let C := negCriterion θ δ 1 (fun _ => c)
  have hOne (z : ℕ → Column α) : negCriterion θ δ 1 z ≤ C := by
    simpa [negCriterion, criterionPrefix, columnPrefix, C] using hc (z 0) (Finset.mem_univ (z 0))
  refine ⟨C, negCriterion_nonneg hδ hθ hs _ _, ?_⟩
  intro t
  induction t with
  | zero => intro z; simp [negCriterion]
  | succ t ih =>
    intro z
    have ha := negCriterion_subadditive hδ hθ hs t 1 z
    push_cast
    linarith [ih z, hOne (shiftPath t z)]

private lemma normalized_criterion_ae [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ₀ θ : Param α}
    (h₀ : InThetaZero θ₀) {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α}
    (hlaw : IsPathLaw θ₀ P e x y) {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ)
    (hs : θ.IsStochastic) {w : ℝ}
    (hw : Tendsto (fun t : ℕ => (∫ ω, θ.pathCriterion (e ω) (x ω) (y ω) t ∂P) / t)
      atTop (𝓝 w)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => θ.pathCriterion (e ω) (x ω) (y ω) t / t)
      atTop (𝓝 w) := by
  classical
  have : Nonempty (Column α) := by
    obtain ⟨a, b, _⟩ := h₀.2.1.h_ne
    exact ⟨matchColumn a b⟩
  let k : Matrix (Column α) (Column α) ℝ := fun s c => columnWeight θ₀ (some s.val) c
  have hk (s c : Column α) : 0 < k s c := columnWeight_pos h₀.2.2 _ _
  have hrow (s : Column α) : ∑ c, k s c = 1 := columnWeight_sum h₀.1 h₀.2.2 _
  obtain ⟨π, hπ₀, hπ₁, hstat⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary
      (Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun s c => (hk s c).le, hrow⟩)
  have hπ (c : Column α) : ∑ s, π s * k s c = π c := by
    simpa [Matrix.vecMul, dotProduct] using congrFun hstat c
  obtain ⟨s, _, ha⟩ := (Finset.sum_pos_iff_of_nonneg (fun s _ => hπ₀ s)).mp
    (by rw [hπ₁]; exact one_pos)
  have hπpos (c : Column α) : 0 < π c := by
    rw [← hπ c]
    exact (mul_pos ha (hk s c)).trans_le
      (Finset.single_le_sum (fun r _ => mul_nonneg (hπ₀ r) (hk r c).le) (Finset.mem_univ s))
  let κ := columnKernel k
  let : IsMarkovKernel κ := columnKernel_markov (fun s c => (hk s c).le) hrow
  let μ := discreteLaw π
  let : IsProbabilityMeasure μ := discreteLaw_prob hπ₀ hπ₁
  let M := markovChainMeasure κ μ
  have hErg : Ergodic (shiftPath 1) M := finite_chain_ergodic hk hrow hπ₀ hπ₁ hπ
  have hmap := observed_path_measure h₀.1 h₀.2.2 hlaw
  have hAC : P.map (pathColumns e x y) ≪ M := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA h0
    change markovChainMeasure κ μ A = 0 at h0
    rw [path_apply _ A hA] at h0
    have hz (r : Column α) : markovChainMeasure κ (Measure.dirac r) A = 0 := by
      have h := Finset.single_le_sum (f := fun c => markovChainMeasure κ (Measure.dirac c) A *
        μ {c}) (fun _ _ => zero_le) (Finset.mem_univ r)
      rw [h0] at h
      apply (mul_eq_zero.mp (le_antisymm h zero_le)).resolve_right
      exact discreteLaw_singleton π r ▸ (ENNReal.ofReal_pos.mpr (hπpos r)).ne'
    rw [hmap]
    change markovChainMeasure κ (discreteLaw (columnWeight θ₀ none)) A = 0
    rw [path_apply _ A hA]
    simp only [hz, zero_mul, Finset.sum_const_zero]
  let X := negCriterion θ δ
  have hXm (t : ℕ) : Measurable (X t) := by
    by_cases ht : t = 0
    · have hzero : X t = fun _ => 0 := by
        funext z
        simp [X, negCriterion, ht]
      rw [hzero]
      exact measurable_const
    · have hnot : X t = fun z => -criterionPrefix θ t z - 2 * Real.log δ := by
        funext z
        exact ite_eq_right ht
      rw [hnot]
      exact (criterionPrefix_measurable θ t).neg.sub_const _
  have hn (t : ℕ) (z : ℕ → Column α) : 0 ≤ X t z := negCriterion_nonneg hδ hθ hs _ _
  obtain ⟨C, hC, hBound⟩ := negCriterion_bound hδ hθ hs
  have hXi (t : ℕ) : Integrable (X t) M := by
    apply Integrable.of_bound (hXm t).aestronglyMeasurable (t * C)
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn t z)]
      exact hBound t z
  obtain ⟨L, hLi, hInv, hL⟩ := StatMech.KingmanSigned.exists_invariant_limit_of_nonneg
    hErg.toMeasurePreserving hXi (fun t => Eventually.of_forall (hn t))
    (fun m n => Eventually.of_forall fun z => by
      rw [shiftPath_iterate]
      exact negCriterion_subadditive hδ hθ hs m n z)
  have hInv' : L ∘ shiftPath 1 =ᵐ[M] L := hInv
  obtain ⟨c, hc⟩ := hErg.ae_eq_const_of_ae_eq_comp_ae hLi.aestronglyMeasurable hInv'
  have hlimX : ∀ᵐ z ∂M, Tendsto (fun n => X n z / n) atTop (𝓝 c) := by
    filter_upwards [hL, hc] with z hz he
    change L z = c at he
    rwa [← he]
  have hshift : Tendsto (fun t : ℕ => 2 * Real.log δ / (t : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
        (2 * Real.log δ)
  have hlimP : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => θ.pathCriterion (e ω) (x ω) (y ω) t / t)
      atTop (𝓝 (-c)) := by
    have hmp := ae_of_ae_map (pathColumns_measurable hlaw).aemeasurable (hAC.ae_le hlimX)
    filter_upwards [hmp] with ω hω
    apply (show Tendsto _ atTop (𝓝 (-c)) from by simpa using hω.neg.sub hshift).congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with t ht
    change -(X t (pathColumns e x y ω) / t) - 2 * Real.log δ / t =
      criterionPrefix θ t (pathColumns e x y ω) / t
    simp only [X, negCriterion, ite_eq_right ht]
    ring
  have hmean : Tendsto (fun t : ℕ => (∫ ω, θ.pathCriterion (e ω) (x ω) (y ω) t ∂P) / t)
      atTop (𝓝 (-c)) := by
    simp_rw [← integral_div]
    have hmeas := pathColumns_measurable hlaw
    have hm (t : ℕ) : Measurable (fun ω => θ.pathCriterion (e ω) (x ω) (y ω) t / (t : ℝ)) :=
      ((criterionPrefix_measurable θ t).comp hmeas).div_const _
    have hb (t : ℕ) (z : ℕ → Column α) :
        ‖criterionPrefix θ t z / (t : ℝ)‖ ≤ C + |2 * Real.log δ| := by
      by_cases ht : t = 0
      · rw [ht, Nat.cast_zero, div_zero, norm_zero]
        exact add_nonneg hC (abs_nonneg _)
      have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
      have hf : criterionPrefix θ t z / t = -(X t z / t) - 2 * Real.log δ / t := by
        simp [X, negCriterion, ht]
        ring
      have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero ht
      rw [Real.norm_eq_abs, hf]
      calc
        _ ≤ |-(X t z / t)| + |2 * Real.log δ / t| := abs_sub _ _
        _ ≤ C + |2 * Real.log δ| := by
          rw [abs_neg, abs_of_nonneg (div_nonneg (hn t z) ht'.le), abs_div, abs_of_pos ht']
          exact add_le_add ((div_le_iff₀ ht').mpr (by simpa only [mul_comm] using hBound t z))
            (div_le_self (abs_nonneg _) ht₁)
    simpa using tendsto_integral_of_dominated_convergence
      (μ := P) (fun _ => C + |2 * Real.log δ|) (fun t => (hm t).aestronglyMeasurable)
      (integrable_const _) (fun t => Eventually.of_forall fun ω => hb t (pathColumns e x y ω))
      hlimP
  exact tendsto_nhds_unique hmean hw ▸ hlimP

end Columns

private lemma continuities {B : Type*} [TopologicalSpace B] {θb : B → Param α}
    (h : ContinuousParam θb) {δ : ℝ} :
    IsClosed {b | (θb b).Ge δ} := by
  have heq : {b | (θb b).Ge δ} =
      (⋂ s, ⋂ t, {b | δ ≤ (θb b).trans s t}) ∩
      (⋂ a, {b | δ ≤ (θb b).f a}) ∩ (⋂ b, {a | δ ≤ (θb a).g b}) ∩
      (⋂ a, ⋂ b, {c | δ ≤ (θb c).h a b}) ∩
      (⋂ a, ⋂ b, ⋂ c, ⋂ d, {z | δ ≤ (θb z).hCtx a b c d}) := by
    ext b
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun hb => ⟨⟨⟨⟨hb.trans, hb.f⟩, hb.g⟩, hb.h⟩, hb.hCtx⟩,
      fun ⟨⟨⟨⟨ht, hf⟩, hg⟩, hh⟩, hc⟩ => ⟨ht, hf, hg, hh, hc⟩⟩
  rw [heq]
  exact ((((isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_le continuous_const (h.trans s t)).inter
    (isClosed_iInter fun a => isClosed_le continuous_const (h.f a))).inter
    (isClosed_iInter fun b => isClosed_le continuous_const (h.g b))).inter
    (isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le continuous_const (h.h a b))).inter
    (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      isClosed_iInter fun d => isClosed_le continuous_const (h.hCtx a b c d))

private lemma close_eventually [Finite α] {B : Type*} [TopologicalSpace B]
    {θb : B → Param α} (h : ContinuousParam θb) (b : B) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 b, (θb b).Close r (θb z) := by
  have coord (f : B → ℝ) (hf : Continuous f) : ∀ᶠ z in 𝓝 b, |f z - f b| ≤ r := by
    have hc : Continuous fun z => |f z - f b| := (hf.sub continuous_const).abs
    exact hc.continuousAt.eventually_le_const (by simpa using hr)
  have ht' (s : PairState) : ∀ᶠ z in 𝓝 b, ∀ t, |(θb z).trans s t - (θb b).trans s t| ≤ r := by
    filter_upwards [coord _ (h.trans s .M), coord _ (h.trans s .X), coord _ (h.trans s .Y)]
      with z hm hx hy t
    cases t
    · exact hm
    · exact hx
    · exact hy
  have ht : ∀ᶠ z in 𝓝 b, ∀ s t, |(θb z).trans s t - (θb b).trans s t| ≤ r := by
    filter_upwards [ht' .M, ht' .X, ht' .Y] with z hm hx hy s
    cases s
    · exact hm
    · exact hx
    · exact hy
  have hf := eventually_all.2 fun a : α => coord _ (h.f a)
  have hg := eventually_all.2 fun b : α => coord _ (h.g b)
  have hh := eventually_all.2 fun a : α => eventually_all.2 fun b : α => coord _ (h.h a b)
  have hk := eventually_all.2 fun a : α => eventually_all.2 fun b : α =>
    eventually_all.2 fun c : α => eventually_all.2 fun d : α => coord _ (h.hCtx a b c d)
  filter_upwards [ht, hf, hg, hh, hk] with z htz hfz hgz hhz hkz
  exact ⟨htz, hfz, hgz, hhz, hkz⟩

private lemma ae_uniform_on_compact {Ω B : Type*} [MeasurableSpace Ω] [TopologicalSpace B]
    {P : Measure Ω} {K : Set B} (hK : IsCompact K) {F : ℕ → Ω → B → ℝ} {W : B → ℝ}
    (hF : ∀ b ∈ K, ∀ᵐ ω ∂P, Tendsto (fun t => F t ω b) atTop (𝓝 (W b)))
    (hlocal : ∀ η > 0, ∀ b ∈ K, ∀ᶠ z in 𝓝 b,
      z ∈ K → |W z - W b| ≤ η ∧ ∀ ω t, 1 ≤ t → |F t ω z - F t ω b| ≤ η) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ t in atTop, ∀ b ∈ K, |F t ω b - W b| < ε := by
  classical
  let η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have covers (n : ℕ) (b : K) : ∃ U : Set B, U ⊆ {z | z ∈ K →
      |W z - W b| ≤ η n ∧ ∀ ω t, 1 ≤ t → |F t ω z - F t ω b| ≤ η n} ∧
      IsOpen U ∧ (b : B) ∈ U :=
    mem_nhds_iff.mp (hlocal (η n) (hη n) b b.property)
  choose U hU hUo hUb using covers
  have cover (n : ℕ) : K ⊆ ⋃ b : K, U n b :=
    fun b hb => mem_iUnion.mpr ⟨⟨b, hb⟩, hUb n ⟨b, hb⟩⟩
  choose S hS using fun n => hK.elim_finite_subcover (U n) (hUo n) (cover n)
  have hcenters : ∀ᵐ ω ∂P, ∀ n (b : S n), Tendsto (fun t => F t ω b.1) atTop
      (𝓝 (W b.1)) := by
    exact ae_all_iff.mpr fun n => ae_all_iff.mpr fun b => hF b.1 b.1.property
  filter_upwards [hcenters] with ω hω ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  have hηε : η n < ε / 3 := hn
  have hcenter : ∀ᶠ t in atTop, ∀ b : S n, |F t ω b.1 - W b.1| < η n :=
    eventually_all.2 fun b => (Metric.tendsto_nhds.mp (hω n b) _ (hη n)).mono
      fun _ ht => by simpa only [Real.dist_eq] using ht
  filter_upwards [hcenter, eventually_ge_atTop 1] with t ht ht₁ b hb
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hS n hb)
  obtain ⟨hzS, hbU⟩ := mem_iUnion.mp hz
  obtain ⟨hW, hF⟩ := hU n z hbU hb
  have heq : F t ω b - W b =
      (F t ω b - F t ω z) + (F t ω z - W z) - (W b - W z) := by ring
  rw [heq]
  calc
    _ ≤ |(F t ω b - F t ω z) + (F t ω z - W z)| + |W b - W z| := abs_sub _ _
    _ ≤ (|F t ω b - F t ω z| + |F t ω z - W z|) + |W b - W z| :=
      add_le_add_left (abs_add_le _ _) _
    _ < ε := by linarith [hF ω t ht₁, ht ⟨z, hzS⟩]

private lemma posterior_of_uniform_limit {B : Type*} [TopologicalSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B] {K : Set B} (hK : IsCompact K) (hKc : IsClosed K)
    {b₀ : B} (hb₀ : b₀ ∈ K) {W : B → ℝ} (hW : ContinuousOn W K)
    (hmax : ∀ b ∈ K, b ≠ b₀ → W b < W b₀)
    {ν : Measure B} [IsProbabilityMeasure ν] (hν : ∀ᵐ b ∂ν, b ∈ K)
    (hνpos : ∀ V ∈ 𝓝 b₀, 0 < ν V) {F Q : ℕ → B → ℝ}
    (hF : ∀ t, 1 ≤ t → ContinuousOn (F t) K)
    (hQ : ∀ t, 1 ≤ t → ∀ b ∈ K, Q t b = Real.exp (t * F t b))
    (hlim : ∀ ε > 0, ∀ᶠ t in atTop, ∀ b ∈ K, |F t b - W b| < ε)
    (m : BoundedContinuousFunction B ℝ) :
    Tendsto (fun t => (∫ b, m b * Q t b ∂ν) / ∫ b, Q t b ∂ν) atTop (𝓝 (m b₀)) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  let U : Set B := {b | dist (m b) (m b₀) < ε / 2}
  have hUo : IsOpen U := isOpen_lt (m.continuous.dist continuous_const) continuous_const
  have hb₀U : b₀ ∈ U := by simp [U, hε]
  have hgap : ∃ d > 0, ∀ b ∈ K, b ∉ U → W b ≤ W b₀ - 4 * d := by
    by_cases hne : (K \ U).Nonempty
    · obtain ⟨a, ha, hma⟩ := (hK.diff hUo).exists_isMaxOn hne (hW.mono sdiff_subset)
      have ha' := hmax a ha.1 (fun e => ha.2 (e ▸ hb₀U))
      refine ⟨(W b₀ - W a) / 4, by linarith, fun b hb hbu => ?_⟩
      have : W b ≤ W a := hma (show b ∈ K \ U from ⟨hb, hbu⟩)
      linarith
    · exact ⟨1, one_pos, fun b hb hbu => (hne ⟨b, hb, hbu⟩).elim⟩
  obtain ⟨d, hd, hgap⟩ := hgap
  have hnear : {b | b ∈ K → W b₀ - d < W b} ∈ 𝓝 b₀ := by
    exact eventually_nhdsWithin_iff.mp ((hW b₀ hb₀).eventually_const_lt (by linarith))
  obtain ⟨V, hV, hVo, hb₀V⟩ := mem_nhds_iff.mp hnear
  have hv : 0 < ν.real V := ENNReal.toReal_pos (hνpos V (hVo.mem_nhds hb₀V)).ne'
    (measure_ne_top _ _)
  let R (t : ℕ) (b : B) := Real.exp (t * (F t b - (W b₀ - 2 * d)))
  let C : ℝ := 2 * ‖m‖
  have hC : 0 ≤ C := by positivity
  have hdecay : Tendsto (fun t : ℕ => C * Real.exp (-(t : ℝ) * d)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun t : ℕ => -(t : ℝ) * d) atTop atBot := by
      convert (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
        (neg_neg_of_pos hd) using 1
      funext n
      ring
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul C
  have hsmall : ∀ᶠ t : ℕ in atTop, C * Real.exp (-(t : ℝ) * d) < ε / 2 * ν.real V :=
    hdecay.eventually_lt_const (by positivity)
  filter_upwards [hlim d hd, eventually_ge_atTop 1, hsmall] with t ht ht₁ htSmall
  have hRc : ContinuousOn (R t) K :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((hF t ht₁).sub continuousOn_const))
  have hRi : Integrable (R t) ν := by
    obtain ⟨a, _, ha⟩ := hK.exists_isMaxOn ⟨b₀, hb₀⟩ hRc
    refine Integrable.of_bound ?_ (R t a) ?_
    · rw [← Measure.restrict_eq_self_of_ae_mem hν]
      exact (hRc.aemeasurable hKc.measurableSet).aestronglyMeasurable
    · filter_upwards [hν] with b hb
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact ha hb
  have hm : Measurable fun b => m b := m.continuous.measurable
  have hmR : Integrable (fun b => m b * R t b) ν := by
    refine (hRi.norm.const_mul ‖m‖).mono' (hm.aemeasurable.mul
      hRi.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun b => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (m.norm_coe_le_norm b) (norm_nonneg _)
  have hden : ν.real V ≤ ∫ b, R t b ∂ν := by
    rw [← integral_indicator_one hVo.measurableSet]
    refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hVo.measurableSet) hRi ?_
    filter_upwards [hν] with b hb
    by_cases hbV : b ∈ V
    · rw [indicator_of_mem hbV]
      change 1 ≤ Real.exp _
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have := hV hbV hb
      have := (abs_lt.mp (ht b hb)).1
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    · rw [indicator_of_notMem hbV]
      exact (Real.exp_pos _).le
  have hdenpos := hv.trans_le hden
  let G : B → ℝ := fun b => (m b - m b₀) * R t b
  have hGi : Integrable G ν := by
    rw [show G = (fun b => m b * R t b) - (fun b => m b₀ * R t b) from by
      funext b
      exact sub_mul _ _ _]
    exact hmR.sub (hRi.const_mul (m b₀))
  have hbound : |∫ b, G b ∂ν| ≤ ε / 2 * (∫ b, R t b ∂ν) +
      C * Real.exp (-(t : ℝ) * d) := by
    have hc : (∫ _ : B, C * Real.exp (-(t : ℝ) * d) ∂ν) =
        C * Real.exp (-(t : ℝ) * d) := by simp
    rw [← integral_const_mul, ← hc]
    rw [← integral_add (hRi.const_mul _) (integrable_const _)]
    apply (abs_integral_le_integral_abs (f := G)).trans
    refine integral_mono_ae hGi.abs ((hRi.const_mul _).add (integrable_const _)) ?_
    filter_upwards [hν] with b hb
    have hRp : 0 ≤ R t b := (Real.exp_pos _).le
    dsimp only [G]
    rw [abs_mul, abs_of_nonneg hRp]
    by_cases hbU : b ∈ U
    · have hel : |m b - m b₀| ≤ ε / 2 := (by simpa only [U, mem_ofPred_eq, Real.dist_eq] using hbU :
          |m b - m b₀| < ε / 2).le
      exact (mul_le_mul_of_nonneg_right hel hRp).trans (le_add_of_nonneg_right (by positivity))
    · have hel : |m b - m b₀| ≤ C := by
        calc
          _ ≤ |m b| + |m b₀| := abs_sub _ _
          _ ≤ C := by
            have h₁ := m.norm_coe_le_norm b
            have h₂ := m.norm_coe_le_norm b₀
            rw [Real.norm_eq_abs] at h₁ h₂
            dsimp [C]
            linarith
      have hExp : R t b ≤ Real.exp (-(t : ℝ) * d) := by
        apply Real.exp_le_exp.mpr
        rw [neg_mul, ← mul_neg]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith [hgap b hb hbU, (abs_lt.mp (ht b hb)).2]
      exact (mul_le_mul hel hExp hRp hC).trans (le_add_of_nonneg_left (by positivity))
  let a := Real.exp (t * (W b₀ - 2 * d))
  have ha : 0 < a := Real.exp_pos _
  have hEq : ∀ᵐ b ∂ν, Q t b = a * R t b := by
    filter_upwards [hν] with b hb
    rw [hQ t ht₁ b hb]
    dsimp only [R, a]
    rw [← Real.exp_add]
    congr 1
    ring
  have hQint : (∫ b, Q t b ∂ν) = a * ∫ b, R t b ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae hEq
  have hmQint : (∫ b, m b * Q t b ∂ν) = a * ∫ b, m b * R t b ∂ν := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hEq] with b hb
    rw [hb, mul_left_comm]
  rw [Real.dist_eq, hmQint, hQint, mul_div_mul_left _ _ ha.ne',
    div_sub' hdenpos.ne', abs_div, abs_of_pos hdenpos, div_lt_iff₀ hdenpos]
  have hGint : (∫ b, G b ∂ν) = (∫ b, m b * R t b ∂ν) - m b₀ * ∫ b, R t b ∂ν := by
    simp only [G, sub_mul, integral_sub hmR (hRi.const_mul _), integral_const_mul]
  rw [mul_comm (∫ b, R t b ∂ν) (m b₀), ← hGint]
  exact hbound.trans_lt (by
    nlinarith [mul_le_mul_of_nonneg_left hden (show 0 ≤ ε / 2 by positivity)])

/-- **Concentration of the posterior** (Arribas-Gil and Matias 2011, Corollary, part ii). Let `α` be
finite, `P` a probability measure, `θ₀ ∈ Θ₀` (`InThetaZero`), and let `e`, `x`, `y` have the law of
`θ₀` (`IsPathLaw θ₀ P e x y`). Let `θb : B → Param α` be a continuous parametrization
(`ContinuousParam`) into parameters whose rows of `π` and laws have total mass `1`
(`Param.IsStochastic`) and that satisfy (i)–(iii), with `B` carrying a measurable structure
containing the open sets. Let `δ > 0` with `B_δ = {β | (θb β).Ge δ}` compact, let `β₀ ∈ B_δ` with
`θb β₀ = θ₀`, let `W β` be the limit of `t⁻¹ ∫ (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P` for
every `β ∈ B_δ`, and assume that `W β < W β₀` for every `β ∈ B_δ` other than `β₀`. Let `ν` be a
probability measure on `B` with `ν (B_δᶜ) = 0` that gives positive mass to every neighbourhood of
`β₀`. Then almost surely, for every bounded continuous `m : B → ℝ`, the posterior mean
`∫ m Q dν / ∫ Q dν` of `m` converges to `m β₀`, where `Q β = (θb β).toHMM.likelihood` of the two
rows of `pathAlignment (e ω) (x ω) (y ω) t`; that is, the posterior laws converge weakly to the
point mass at `β₀`.

Source: A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Corollary, part ii). The
compactness of `B_δ` is a hypothesis here. -/
public theorem tendsto_posterior [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {θ₀ : Param α} (h₀ : InThetaZero θ₀)
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α} (hlaw : IsPathLaw θ₀ P e x y)
    {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    (θb : B → Param α) (hθb : ContinuousParam θb)
    (hΘ : ∀ β, (θb β).IsStochastic ∧ (θb β).Identifiable) {δ : ℝ} (hδ : 0 < δ)
    (hcomp : IsCompact {β | (θb β).Ge δ}) {β₀ : B} (hβ₀ : θb β₀ = θ₀) (hβ₀δ : (θb β₀).Ge δ)
    (W : B → ℝ)
    (hW : ∀ β, (θb β).Ge δ →
      Tendsto (fun t : ℕ => (∫ ω, (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop
        (𝓝 (W β)))
    (huniq : ∀ β, (θb β).Ge δ → β ≠ β₀ → W β < W β₀) (ν : Measure B) [IsProbabilityMeasure ν]
    (hν : ν {β | ¬ (θb β).Ge δ} = 0) (hνpos : ∀ U ∈ 𝓝 β₀, 0 < ν U) :
    ∀ᵐ ω ∂P, ∀ m : BoundedContinuousFunction B ℝ, Tendsto (fun t : ℕ =>
      (∫ β, m β * (θb β).toHMM.likelihood
          ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.fst)
          ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.snd) ∂ν) /
        ∫ β, (θb β).toHMM.likelihood ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.fst)
          ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.snd) ∂ν) atTop (𝓝 (m β₀))
    := by
  let K : Set B := {β | (θb β).Ge δ}
  let F (t : ℕ) (ω : Ω) (β : B) := (θb β).pathCriterion (e ω) (x ω) (y ω) t / (t : ℝ)
  have hKc : IsClosed K := continuities hθb
  have hK₀ : β₀ ∈ K := hβ₀δ
  have htrue : InThetaZero θ₀ :=
    ⟨h₀.1, h₀.2.1, (hβ₀ ▸ hβ₀δ).pos hδ⟩
  have hpoint (b : B) (hb : b ∈ K) : ∀ᵐ ω ∂P,
      Tendsto (fun t => F t ω b) atTop (𝓝 (W b)) :=
    normalized_criterion_ae htrue hlaw hδ hb (hΘ b).1 (hW b hb)
  have hlocal (η : ℝ) (hη : 0 < η) (b : B) (hb : b ∈ K) : ∀ᶠ z in 𝓝 b,
      z ∈ K → |W z - W b| ≤ η ∧ ∀ ω t, 1 ≤ t → |F t ω z - F t ω b| ≤ η := by
    obtain ⟨r, hr, hmod⟩ := Param.uniformEquicontinuous_pathCriterion (α := α) hδ hη
    filter_upwards [close_eventually hθb b hr] with z hz hzK
    have hf (ω : Ω) (t : ℕ) (ht : 1 ≤ t) : |F t ω z - F t ω b| ≤ η :=
      hmod (θb z) (θb b) hzK hb hz.symm (e ω) (x ω) (y ω) t ht
    refine ⟨?_, hf⟩
    have hpair : ∀ᵐ ω ∂P, Tendsto (fun t => F t ω z) atTop (𝓝 (W z)) ∧
        Tendsto (fun t => F t ω b) atTop (𝓝 (W b)) :=
      (hpoint z hzK).and (hpoint b hb)
    obtain ⟨ω, hwz, hwb⟩ := hpair.exists
    exact le_of_tendsto (hwz.sub hwb).abs
      ((eventually_ge_atTop 1).mono fun t ht => hf ω t ht)
  have hWc : ContinuousOn W K := by
    intro b hb
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h := eventually_nhdsWithin_iff.mpr (hlocal (ε / 2) (by positivity) b hb)
    exact h.mono fun z hz => by rw [Real.dist_eq]; linarith [hz.1]
  have hFc (ω : Ω) (t : ℕ) (ht : 1 ≤ t) : ContinuousOn (F t ω) K := by
    intro b hb
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h := eventually_nhdsWithin_iff.mpr (hlocal (ε / 2) (by positivity) b hb)
    exact h.mono fun z hz => by rw [Real.dist_eq]; linarith [hz.2 ω t ht]
  have hνK : ∀ᵐ b ∂ν, b ∈ K := ae_iff.mpr hν
  filter_upwards [ae_uniform_on_compact hcomp hpoint hlocal] with ω hω m
  let Q (t : ℕ) (b : B) := (θb b).toHMM.likelihood
    ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.fst)
    ((pathAlignment (e ω) (x ω) (y ω) t).filterMap Prod.snd)
  have hQ (t : ℕ) (ht : 1 ≤ t) (b : B) (hb : b ∈ K) :
      Q t b = Real.exp (t * F t ω b) := by
    have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt ht)
    change Q t b = Real.exp (t * (Real.log (Q t b) / t))
    have hp : (θb b).Pos := Param.Ge.pos hb hδ
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ ht', Real.exp_log (Param.likelihood_pos hp _ _)]
  exact posterior_of_uniform_limit hcomp hKc hK₀ hWc huniq hνK hνpos (hFc ω) hQ hω m

end WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted
