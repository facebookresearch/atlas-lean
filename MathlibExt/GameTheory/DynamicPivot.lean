/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VCG
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Integral
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic

/-! # The dynamic pivot mechanism

History-dependent policies induce period laws for actual states, reports and allocations.
The dynamic pivot charges the discounted externality to the other agents.
-/

@[expose] public section

namespace MathlibExt.GameTheory.DynamicPivotWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.GameTheory.MechanismDesign

abbrev State {ι : Type*} (Θ : ι → Type*) := ∀ i, Θ i

abbrev OthersState {ι : Type*} (Θ : ι → Type*) (i : ι) := ∀ j : {j // j ≠ i}, Θ j.1

def restrictState {ι : Type*} {Θ : ι → Type*} (i : ι) (s : State Θ) :
    OthersState Θ i := fun j => s j.1

/-- The history of length `t`: the actual states, reported states and allocations of periods
`0, …, t - 1`, in order. -/
abbrev History (S A : Type*) (t : ℕ) := Fin t → S × S × A

/-- A policy chooses, in each period `t`, a random pair (report profile, allocation) by a Markov
kernel from the length-`t` history of actual states, reports and allocations and the actual
current state. -/
structure AllocationPolicy (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  kernel : ∀ t, Kernel (History S A t × S) (S × A)
  markov : ∀ t, IsMarkovKernel (kernel t)

instance policy_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (π : AllocationPolicy S A) (t : ℕ) : IsMarkovKernel (π.kernel t) := π.markov t

def nextHistory {S A : Type*} (t : ℕ)
    (x : ((History S A t × S) × (S × A)) × S) : History S A (t + 1) × S :=
  (Fin.snoc x.1.1.1 (x.1.1.2, x.1.2.1, x.1.2.2), x.2)

theorem measurable_nextHistory {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (t : ℕ) : Measurable (nextHistory (S := S) (A := A) t) := by
  apply Measurable.prodMk _ measurable_snd
  apply Measurable.of_eval
  intro k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [Fin.snoc_last]
    fun_prop
  · simp only [Fin.snoc_castSucc]
    fun_prop

/-- One period of play under the policy `π`: from the history and the actual current state, draw
a report profile and an allocation from `π`, draw the next actual state from `K` at the current
actual state and the chosen allocation, and append (actual state, report profile, allocation) to
the history. -/
noncomputable def nextKernel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (π : AllocationPolicy S A) (t : ℕ) :
    Kernel (History S A t × S) (History S A (t + 1) × S) :=
  ((Kernel.id.prod (K.comap (fun x : (History S A t × S) × (S × A) =>
      (x.1.2, x.2.2)) (by fun_prop))).map (nextHistory t)) ∘ₖ
    (Kernel.id.prod (π.kernel t))

instance nextKernel_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) [IsMarkovKernel K] (π : AllocationPolicy S A) (t : ℕ) :
    IsMarkovKernel (nextKernel K π t) := by
  unfold nextKernel
  have := Kernel.IsMarkovKernel.map
    (Kernel.id.prod (K.comap (fun x : (History S A t × S) × (S × A) =>
      (x.1.2, x.2.2)) (by fun_prop))) (measurable_nextHistory t)
  infer_instance

/-- From a length-`t` history and the actual current state, the law of the actual state, report
profile and allocation `n` periods later under the policy `π`. -/
noncomputable def periodLaw {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (π : AllocationPolicy S A) :
    (n t : ℕ) → Kernel (History S A t × S) (S × S × A)
  | 0, t => (Kernel.id.prod (π.kernel t)).map
      (fun x : (History S A t × S) × (S × A) => (x.1.2, x.2.1, x.2.2))
  | n + 1, t => periodLaw K π n (t + 1) ∘ₖ nextKernel K π t

instance periodLaw_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) [IsMarkovKernel K] (π : AllocationPolicy S A) (n t : ℕ) :
    IsMarkovKernel (periodLaw K π n t) := by
  induction n generalizing t with
  | zero =>
    exact Kernel.IsMarkovKernel.map _ (by fun_prop)
  | succ n ih =>
    change IsMarkovKernel (periodLaw K π n (t + 1) ∘ₖ nextKernel K π t)
    have := ih (t + 1)
    infer_instance

noncomputable def expectedFlow {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (π : AllocationPolicy S A) (u : S → S → A → ℝ)
    (n t : ℕ) (h : History S A t) (s : S) : ℝ :=
  ∫ x, u x.1 x.2.1 x.2.2 ∂periodLaw K π n t (h, s)

noncomputable def discountedUtility {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (δ : ℝ) (π : AllocationPolicy S A) (u : S → S → A → ℝ)
    (t : ℕ) (h : History S A t) (s : S) : ℝ :=
  ∑' n : ℕ, δ ^ n * expectedFlow K π u n t h s

noncomputable def initialLaw {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (π : AllocationPolicy S A) (μ : Measure S) (n : ℕ) :
    Measure (S × S × A) :=
  (μ.map (fun s => ((Fin.elim0 : History S A 0), s))).bind (periodLaw K π n 0)

/-- Value flows have uniformly bounded expected absolute values: one constant `C ≥ 0` bounds
`E|v_i|` (and `v_i` is integrable) for every agent `i`, every period `n` and every allocation
policy, when the initial actual state is drawn from `μ`. The bound concerns expectations, not
values at each state. -/
def BoundedExpectedFlows {ι S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (v : ι → S → A → ℝ) (μ : Measure S) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (π : AllocationPolicy S A) n i,
    Integrable (fun x : S × S × A => v i x.1 x.2.2) (initialLaw K π μ n) ∧
      (∫ x, |v i x.1 x.2.2| ∂initialLaw K π μ n) ≤ C

noncomputable def optimalWelfare {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (δ : ℝ) (w : S → A → ℝ) (s : S) : ℝ :=
  sSup {x | ∃ π : AllocationPolicy S A,
    x = discountedUtility K δ π (fun s _ a => w s a) 0 Fin.elim0 s}

noncomputable def stationaryPolicy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (α : S → A) (hα : Measurable α) : AllocationPolicy S A where
  kernel _ := Kernel.deterministic (fun x => (x.2, α x.2))
    (measurable_snd.prodMk (hα.comp measurable_snd))
  markov _ := inferInstance

/-- A reporting strategy of agent `i` chooses, in each period, a random report of its state by a
Markov kernel from the past public reports and allocations, its own past states and its current
state. -/
structure ReportingStrategy {ι A : Type*} (Θ : ι → Type*)
    [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A] (i : ι) where
  kernel : ∀ t, Kernel ((Fin t → State Θ × A) × (Fin t → Θ i) × Θ i) (Θ i)
  markov : ∀ t, IsMarkovKernel (kernel t)

noncomputable def truthful {ι A : Type*} {Θ : ι → Type*}
    [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A] (i : ι) :
    ReportingStrategy (A := A) Θ i where
  kernel _ := Kernel.deterministic (fun x => x.2.2) (by fun_prop)
  markov _ := inferInstance

def privateView {ι A : Type*} {Θ : ι → Type*} (i : ι) (t : ℕ)
    (x : History (State Θ) A t × State Θ) :
    (Fin t → State Θ × A) × (Fin t → Θ i) × Θ i :=
  ((fun k => ((x.1 k).2.1, (x.1 k).2.2)), (fun k => (x.1 k).1 i), x.2 i)

/-- The allocation policy when agent `i` reports by the strategy `σ` from its own information,
every other agent reports its actual current state, and the allocation rule `α` is applied to
the report profile. -/
noncomputable def reportingPolicy {ι A : Type*} {Θ : ι → Type*} [DecidableEq ι]
    [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A]
    (α : State Θ → A) (hα : Measurable α) (i : ι)
    (σ : ReportingStrategy (A := A) Θ i) : AllocationPolicy (State Θ) A where
  kernel t := (Kernel.id.prod ((σ.kernel t).comap (privateView i t) (by
    unfold privateView
    fun_prop))).map (fun x =>
      let r := Function.update x.1.2 i x.2
      (r, α r))
  markov t := by
    have : IsMarkovKernel (σ.kernel t) := σ.markov t
    apply Kernel.IsMarkovKernel.map
    apply Measurable.prodMk _ (hα.comp _)
    all_goals
      apply Measurable.of_eval
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        fun_prop
      · simp only [Function.update_of_ne hj]
        fun_prop

noncomputable def qWelfare {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (K : Kernel (S × A) S) (δ : ℝ) (w : S → A → ℝ) (W : S → ℝ)
    (s : S) (a : A) : ℝ := w s a + δ * ∫ s', W s' ∂K (s, a)

/-- Agent `i`'s payment at the report profile `s`: the others' welfare at the allocation
`αWithout i` chosen without `i` minus their welfare at `α s`, plus `δ` times the difference of
the expected values of `WWithout i` at the others' next state after those two allocations. -/
noncomputable def pivotPayment {ι A : Type*} {Θ : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A]
    (v : ∀ i, Θ i → A → ℝ) (N : ∀ i, Kernel (OthersState Θ i × A) (OthersState Θ i))
    (δ : ℝ) (α : State Θ → A) (αWithout : ∀ i, OthersState Θ i → A)
    (WWithout : ∀ i, OthersState Θ i → ℝ) (s : State Θ) (i : ι) : ℝ :=
  let z := restrictState i s
  let b := αWithout i z
  VCG.othersWelfare (fun j => v j (s j)) i b -
    VCG.othersWelfare (fun j => v j (s j)) i (α s) + δ *
      ((∫ z', WWithout i z' ∂N i (z, b)) -
        ∫ z', WWithout i z' ∂N i (z, α s))

section Selection

private theorem measurable_select_finset {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (p : S → A → Prop) (hp : ∀ a, MeasurableSet {s | p s a}) (d : A) (l : Finset A) :
    ∃ α : S → A, Measurable α ∧ ∀ s, (∃ a ∈ l, p s a) → p s (α s) := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨fun _ => d, measurable_const, by simp⟩
  | insert a l _ ih =>
    obtain ⟨α, hα, hh⟩ := ih
    refine ⟨{s | p s a}.piecewise (fun _ => a) α,
      Measurable.piecewise (hp a) measurable_const hα, ?_⟩
    intro s hs
    by_cases ha : p s a
    · simp [Set.piecewise, ha]
    · simp only [Set.piecewise, Set.mem_ofPred_eq, ite_eq_right ha]
      apply hh
      obtain ⟨b, hb, hpb⟩ := hs
      exact ⟨b, (Finset.mem_insert.mp hb).resolve_left (fun e => ha (e ▸ hpb)), hpb⟩

private theorem measurable_maximizer {S A B : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Finite A] [Nonempty A] [LinearOrder B] (f : S → A → B)
    (hf : ∀ a b, MeasurableSet {s | f s a ≤ f s b}) :
    ∃ α : S → A, Measurable α ∧ ∀ s b, f s b ≤ f s (α s) := by
  classical
  let := Fintype.ofFinite A
  let p : S → A → Prop := fun s a => ∀ b, f s b ≤ f s a
  have hp (a : A) : MeasurableSet {s | p s a} := by
    simpa only [p, Set.ofPred_forall] using MeasurableSet.iInter (fun b => hf b a)
  obtain ⟨α, hα, hh⟩ := measurable_select_finset p hp (Classical.arbitrary A) Finset.univ
  refine ⟨α, hα, fun s => hh s ?_⟩
  obtain ⟨a, ha, hm⟩ := Finset.univ.exists_max_image (f s) Finset.univ_nonempty
  exact ⟨a, ha, fun b => hm b (Finset.mem_univ _)⟩

end Selection

open scoped ENNReal

section Occupation

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

private theorem initialLaw_dirac (K : Kernel (S × A) S) (π : AllocationPolicy S A)
    (s : S) (n : ℕ) : initialLaw K π (Measure.dirac s) n = periodLaw K π n 0 (Fin.elim0, s) := by
  unfold initialLaw
  rw [Measure.map_dirac' (show Measurable (fun s : S => ((Fin.elim0 : History S A 0), s)) by
    fun_prop),
    Measure.dirac_bind (periodLaw K π n 0).measurable]

private theorem lintegral_pair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (g : X × Y → ℝ≥0∞) (hg : Measurable g) (x : X) :
    ∫⁻ p, g p ∂(Kernel.id.prod κ) x = ∫⁻ y, g (x, y) ∂κ x := by
  rw [Kernel.prod_apply, Kernel.id_apply, lintegral_prod _ hg.aemeasurable]
  exact lintegral_dirac' _ (by fun_prop)

private theorem period_zero (K : Kernel (S × A) S) (π : AllocationPolicy S A)
    (f : S × S × A → ℝ≥0∞) (hf : Measurable f) {t : ℕ} (x : History S A t × S) :
    ∫⁻ p, f p ∂periodLaw K π 0 t x = ∫⁻ ra, f (x.2, ra) ∂π.kernel t x := by
  rw [periodLaw, Kernel.lintegral_map _ (by fun_prop) _ hf, lintegral_pair _ _ (by fun_prop)]

private theorem next_state (K : Kernel (S × A) S) [IsMarkovKernel K] (π : AllocationPolicy S A)
    (g : S → ℝ≥0∞) (hg : Measurable g) {t : ℕ} (x : History S A t × S) :
    ∫⁻ p, g p.2 ∂nextKernel K π t x = ∫⁻ ra, ∫⁻ y, g y ∂K (x.2, ra.2) ∂π.kernel t x := by
  unfold nextKernel
  rw [Kernel.lintegral_comp]
  swap
  · exact hg.comp measurable_snd
  rw [lintegral_pair _ _ (by fun_prop)]
  apply lintegral_congr
  intro ra
  rw [Kernel.lintegral_map _ (measurable_nextHistory t) _ (by fun_prop),
    lintegral_pair _ _ (by exact (hg.comp measurable_snd))]
  rfl

private theorem occupation_step (K : Kernel (S × A) S) [IsMarkovKernel K]
    (π : AllocationPolicy S A) (g : S → ℝ≥0∞) (hg : Measurable g) (n t : ℕ)
    (x : History S A t × S) :
    ∫⁻ p, g p.1 ∂periodLaw K π (n + 1) t x =
      ∫⁻ p, ∫⁻ y, g y ∂K (p.1, p.2.2) ∂periodLaw K π n t x := by
  induction n generalizing t with
  | zero =>
    change ∫⁻ p, g p.1 ∂(periodLaw K π 0 (t + 1) ∘ₖ nextKernel K π t) x = _
    rw [Kernel.lintegral_comp]
    swap
    · exact hg.comp measurable_fst
    calc
      _ = ∫⁻ p, g p.2 ∂nextKernel K π t x := by
        apply lintegral_congr
        intro p
        rw [period_zero _ _ _ (by fun_prop)]
        simp
      _ = _ := by rw [next_state K π g hg, period_zero _ _ _ (by fun_prop)]
  | succ n ih =>
    change ∫⁻ p, g p.1 ∂(periodLaw K π (n + 1) (t + 1) ∘ₖ nextKernel K π t) x =
      ∫⁻ p, ∫⁻ y, g y ∂K (p.1, p.2.2) ∂(periodLaw K π n (t + 1) ∘ₖ nextKernel K π t) x
    rw [Kernel.lintegral_comp _ _ _ (show Measurable (fun p : S × S × A => g p.1) by fun_prop),
      Kernel.lintegral_comp _ _ _ (show Measurable (fun p : S × S × A =>
        ∫⁻ y, g y ∂K (p.1, p.2.2)) by fun_prop)]
    exact lintegral_congr (fun p => ih _ p)

end Occupation

section Terminal

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Finite A] [Nonempty A]

private noncomputable def terminalQ (K : Kernel (S × A) S) (c : S × A → ℝ≥0∞) :
    ℕ → S × A → ℝ≥0∞
  | 0 => c
  | n + 1 => fun sa => ∫⁻ y, ⨆ b : A, terminalQ K c n (y, b) ∂K sa

omit [Nonempty A] in
private theorem measurable_terminalQ (K : Kernel (S × A) S) (c : S × A → ℝ≥0∞)
    (hc : Measurable c) (n : ℕ) : Measurable (terminalQ K c n) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    change Measurable (fun sa => ∫⁻ y, ⨆ b : A, terminalQ K c n (y, b) ∂K sa)
    fun_prop

private noncomputable def stagePolicy (α : ℕ → S → A) (hα : ∀ n, Measurable (α n)) :
    AllocationPolicy S A where
  kernel t := (stationaryPolicy (α t) (hα t)).kernel t
  markov t := inferInstanceAs (IsMarkovKernel ((stationaryPolicy (α t) (hα t)).kernel t))

private theorem realize_terminal (K : Kernel (S × A) S) [IsMarkovKernel K]
    (c : S × A → ℝ≥0∞) (hc : Measurable c) (m : ℕ) :
    ∃ π : AllocationPolicy S A, ∀ s, (⨆ a, terminalQ K c m (s, a)) =
      ∫⁻ p, c (p.1, p.2.2) ∂initialLaw K π (Measure.dirac s) m := by
  classical
  have hex (n : ℕ) := measurable_maximizer (fun (s : S) (a : A) => terminalQ K c n (s, a))
    (fun a b => measurableSet_le ((measurable_terminalQ K c hc n).comp
      (measurable_id.prodMk ((measurable_const : Measurable fun _ : S => a))))
      ((measurable_terminalQ K c hc n).comp
      (measurable_id.prodMk ((measurable_const : Measurable fun _ : S => b)))))
  choose α hα hmax using hex
  let π := stagePolicy (fun t => α (m - t)) (fun t => hα (m - t))
  have hsel (n : ℕ) (s : S) : (⨆ a, terminalQ K c n (s, a)) =
      terminalQ K c n (s, α n s) :=
    le_antisymm (iSup_le (hmax n s)) (le_iSup (fun a => terminalQ K c n (s, a)) _)
  have eval (n t : ℕ) (hn : n + t = m) (x : History S A t × S) :
      (∫⁻ p, c (p.1, p.2.2) ∂periodLaw K π n t x) = ⨆ a, terminalQ K c n (x.2, a) := by
    induction n generalizing t with
    | zero =>
      rw [period_zero K π _ (by fun_prop), hsel]
      have ht : m - t = 0 := by omega
      simp [π, stagePolicy, stationaryPolicy, Kernel.deterministic_apply, ht, terminalQ,
        lintegral_dirac' _ (show Measurable (fun y : S × A => c (x.2, y.2)) by fun_prop)]
    | succ n ih =>
      rw [periodLaw, Kernel.lintegral_comp]
      · calc
          _ = ∫⁻ y, ⨆ a, terminalQ K c n (y.2, a) ∂nextKernel K π t x :=
            lintegral_congr (fun y => ih (t + 1) (by omega) y)
          _ = _ := by
            rw [next_state K π (fun s => ⨆ a, terminalQ K c n (s, a))
              (.iSup fun a => (measurable_terminalQ K c hc n).comp
                (measurable_id.prodMk measurable_const)), hsel]
            have ht : m - t = n + 1 := by omega
            change (∫⁻ ra : S × A, terminalQ K c (n + 1) (x.2, ra.2)
              ∂Measure.dirac (x.2, α (m - t) x.2)) = _
            rw [ht, lintegral_dirac' _ (show Measurable (fun ra : S × A =>
              terminalQ K c (n + 1) (x.2, ra.2)) from
              (measurable_terminalQ K c hc (n + 1)).comp (measurable_const.prodMk measurable_snd))]
      · fun_prop
  exact ⟨π, fun s => by rw [initialLaw_dirac]; exact (eval m 0 (by omega) (Fin.elim0, s)).symm⟩

end Terminal

section Bellman

open Filter Topology

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nonempty A]

private noncomputable def updateValue (K : Kernel (S × A) S) (δ : ℝ) (w : S → A → ℝ)
    (V : S → ℝ) (s : S) : ℝ := Finset.univ.sup' Finset.univ_nonempty (qWelfare K δ w V s)

omit [MeasurableSpace A] in
private theorem measurable_finmax (f : S → A → ℝ) (hf : ∀ a, Measurable (fun s => f s a)) :
    Measurable (fun s => Finset.univ.sup' Finset.univ_nonempty (f s)) := by
  classical
  suffices ∀ (l : Finset A) (hl : l.Nonempty), Measurable (fun s => l.sup' hl (f s)) by
    exact this _ _
  intro l
  induction l using Finset.induction_on with
  | empty => simp
  | insert a l ha ih =>
    intro h
    by_cases hl : l.Nonempty
    · simpa only [Finset.sup'_insert hl] using (hf a).max (ih hl)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hl
      subst l
      simpa using hf a

omit [Fintype A] [Nonempty A] in
private theorem measurable_q (K : Kernel (S × A) S) [IsMarkovKernel K] (δ : ℝ) (w : S → A → ℝ)
    (hw : Measurable (Function.uncurry w)) {V : S → ℝ} (hV : Measurable V) (a : A) :
    Measurable (fun s => qWelfare K δ w V s a) := by
  unfold qWelfare
  apply (hw.comp (measurable_id.prodMk measurable_const)).add
  apply measurable_const.mul
  have h : Measurable (fun sa : S × A => ∫ y, V y ∂K sa) := by
    exact hV.stronglyMeasurable.integral_kernel.measurable
  exact h.comp (measurable_id.prodMk measurable_const)

omit [Fintype A] in
private theorem bellman_between_barriers [Finite A] (K : Kernel (S × A) S) [IsMarkovKernel K]
    (δ : ℝ) (hδ : 0 ≤ δ) (w : S → A → ℝ) (hw : Measurable (Function.uncurry w))
    (D : S → ℝ) (hD : Measurable D) (hpos : ∀ s, 0 ≤ D s)
    (hInt : ∀ s a, Integrable D (K (s, a)))
    (hbar : ∀ s a, |w s a| + δ * (∫ y, D y ∂K (s, a)) ≤ D s) :
    ∃ V : S → ℝ, Measurable V ∧ (∀ s, |V s| ≤ D s) ∧
      ∃ α : S → A, Measurable α ∧ ∀ s, V s = qWelfare K δ w V s (α s) ∧
        ∀ a, qWelfare K δ w V s a ≤ V s := by
  classical
  let := Fintype.ofFinite A
  let T := updateValue K δ w
  let U : ℕ → S → ℝ := fun n => T^[n] (fun s => -D s)
  have hsuc (n : ℕ) : U (n + 1) = T (U n) := Function.iterate_succ_apply' _ _ _
  have hUm (n : ℕ) : Measurable (U n) := by
    induction n with
    | zero => exact hD.neg
    | succ n ih => exact hsuc n ▸ measurable_finmax _ (measurable_q K δ w hw ih)
  have int_of_bound (f : S → ℝ) (hf : Measurable f) (hb : ∀ s, |f s| ≤ D s) (s : S) (a : A) :
      Integrable f (K (s, a)) := (hInt s a).mono' hf.aestronglyMeasurable
        (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hbq (f : S → ℝ) (hf : Measurable f) (hb : ∀ s, |f s| ≤ D s) (s : S) (a : A) :
      |qWelfare K δ w f s a| ≤ D s := by
    have h1 := abs_integral_le_integral_abs (μ := K (s, a)) (f := f)
    have h2 := integral_mono (int_of_bound f hf hb s a).abs (hInt s a) hb
    calc
      _ ≤ |w s a| + |δ * ∫ y, f y ∂K (s, a)| := abs_add_le _ _
      _ = |w s a| + δ * |∫ y, f y ∂K (s, a)| := by rw [abs_mul, abs_of_nonneg hδ]
      _ ≤ _ := (add_le_add_right (mul_le_mul_of_nonneg_left (h1.trans h2) hδ) _).trans (hbar s a)
  have hbU (n : ℕ) (s : S) : |U n s| ≤ D s := by
    induction n generalizing s with
    | zero => simp [U, abs_of_nonneg (hpos s)]
    | succ n ih =>
      rw [hsuc]
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qWelfare K δ w (U n) s)
      change |Finset.univ.sup' _ _| ≤ _
      rw [ha]
      exact hbq _ (hUm n) ih s a
  have hmono : ∀ n, U n ≤ U (n + 1) := by
    intro n
    induction n with
    | zero => exact fun s => (abs_le.mp (hbU 1 s)).1
    | succ n ih =>
      intro s
      rw [hsuc (n + 1), hsuc n]
      apply Finset.sup'_le
      intro a _
      refine le_trans ?_ (Finset.le_sup' (qWelfare K δ w (T (U n)) s) (Finset.mem_univ a))
      unfold qWelfare
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ hδ
      rw [← hsuc]
      exact integral_mono (int_of_bound _ (hUm n) (hbU n) s a)
        (int_of_bound _ (hUm _) (hbU _) s a) ih
  let V := fun s => ⨆ n, U n s
  have hbdd (s : S) : BddAbove (Set.range (fun n => U n s)) :=
    ⟨D s, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hbU n s)).2⟩
  have hlim (s : S) : Tendsto (fun n => U n s) atTop (𝓝 (V s)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hmono n s) (hbdd s)
  have hVm : Measurable V := measurable_of_tendsto_metrizable hUm (tendsto_pi_nhds.mpr hlim)
  have hbV (s : S) : |V s| ≤ D s := le_of_tendsto' (hlim s).abs (fun n => hbU n s)
  have hql (s : S) (a : A) : Tendsto (fun n => qWelfare K δ w (U n) s a) atTop
      (𝓝 (qWelfare K δ w V s a)) := by
    apply tendsto_const_nhds.add
    apply tendsto_const_nhds.mul
    apply tendsto_integral_of_dominated_convergence D
    · exact fun n => (hUm n).aestronglyMeasurable
    · exact hInt s a
    · exact fun n => .of_forall fun y => by simpa only [Real.norm_eq_abs] using hbU n y
    · exact .of_forall hlim
  have hfix (s : S) : V s = T V s := by
    have h1 : ∀ a, qWelfare K δ w V s a ≤ V s := fun a => le_of_tendsto_of_tendsto'
      (hql s a) ((hlim s).comp (tendsto_add_atTop_nat 1)) (fun n => by
        change _ ≤ U (n + 1) s
        rw [hsuc]; exact Finset.le_sup' _ (Finset.mem_univ a))
    apply le_antisymm _ (Finset.sup'_le _ _ (fun a _ => h1 a))
    apply le_of_tendsto' ((hlim s).comp (tendsto_add_atTop_nat 1))
    intro n
    change U (n + 1) s ≤ _
    rw [hsuc]
    refine Finset.sup'_le _ _ fun a _ => le_trans ?_ (Finset.le_sup' (qWelfare K δ w V s)
      (Finset.mem_univ a))
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hδ
    exact integral_mono (int_of_bound _ (hUm n) (hbU n) s a) (int_of_bound _ hVm hbV s a)
      (fun y => le_ciSup (hbdd y) n)
  obtain ⟨α, hα, hbest⟩ := measurable_maximizer (qWelfare K δ w V) (fun a b =>
    measurableSet_le (measurable_q K δ w hw hVm a) (measurable_q K δ w hw hVm b))
  refine ⟨V, hVm, hbV, α, hα, fun s => ⟨?_, ?_⟩⟩
  · calc V s = T V s := hfix s
         _ = _ := le_antisymm (Finset.sup'_le _ _ (fun a _ => hbest s a))
           (Finset.le_sup' _ (Finset.mem_univ _))
  · intro a
    exact (Finset.le_sup' (qWelfare K δ w V s) (Finset.mem_univ a)).trans_eq (hfix s).symm

end Bellman

section Envelope

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Finite A]

private noncomputable def envelope (K : Kernel (S × A) S) (c : S × A → ℝ≥0∞)
    (b : ℝ≥0∞) (s : S) := ∑' n : ℕ, b ^ n * ⨆ a, terminalQ K c n (s, a)

private theorem measurable_envelope (K : Kernel (S × A) S) (c : S × A → ℝ≥0∞)
    (hc : Measurable c) (b : ℝ≥0∞) : Measurable (envelope K c b) := by
  unfold envelope
  have h (n : ℕ) : Measurable (fun s => b ^ n * ⨆ a, terminalQ K c n (s, a)) :=
    measurable_const.mul (.iSup fun a => (measurable_terminalQ K c hc n).comp
      (measurable_id.prodMk measurable_const))
  exact Measurable.tsum h

private theorem envelope_drift (K : Kernel (S × A) S) (c : S × A → ℝ≥0∞) (hc : Measurable c)
    (b : ℝ≥0∞) (s : S) (a : A) : c (s, a) + b * (∫⁻ y, envelope K c b y ∂K (s, a)) ≤
      envelope K c b s := by
  classical
  let R := fun n (y : S) => ⨆ e, terminalQ K c n (y, e)
  have hm (n : ℕ) : Measurable (R n) := .iSup fun e => (measurable_terminalQ K c hc n).comp
    (measurable_id.prodMk measurable_const)
  calc
    _ = c (s, a) + ∑' n : ℕ, b * (b ^ n * ∫⁻ y, R n y ∂K (s, a)) := by
      unfold envelope
      rw [lintegral_tsum, ← ENNReal.tsum_mul_left]
      · congr 1
        apply tsum_congr
        intro n
        rw [lintegral_const_mul _ (hm n)]
      · intro n
        exact (measurable_const.mul (hm n)).aemeasurable
    _ ≤ R 0 s + ∑' n : ℕ, b ^ (n + 1) * R (n + 1) s := by
      apply add_le_add (le_iSup (fun a => terminalQ K c 0 (s, a)) a)
      apply tsum_le_tsum
      intro n
      change b * (b ^ n * _) ≤ b ^ (n + 1) * R (n + 1) s
      rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (le_iSup (fun a => terminalQ K c (n + 1) (s, a)) a) zero_le
    _ = _ := by
      unfold envelope
      let f := fun n => b ^ n * R n s
      have hf : Summable f := CompleteLattice.summable
      have ht : Summable (fun n => f (n + 1)) := CompleteLattice.summable
      have hh (n : ℕ) : f 0 + ∑ k ∈ Finset.range n, f (k + 1) =
          ∑ k ∈ Finset.range (n + 1), f k := by rw [Finset.sum_range_succ']; exact add_comm _ _
      have hl := Filter.Tendsto.add (tendsto_const_nhds (x := f 0)) ht.hasSum.tendsto_sum_nat
      have hr := hf.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have hy : f 0 + (∑' n, f (n + 1)) = ∑' n, f n :=
        tendsto_nhds_unique hl (hr.congr fun n => (hh n).symm)
      simpa only [f, pow_zero, one_mul] using hy

omit [Finite A] in
private theorem envelope_ne_top (K : Kernel (S × A) S) (c : S × A → ℝ≥0∞)
    {b : ℝ≥0∞} (hb : b < 1) (s : S)
    (h : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n a, terminalQ K c n (s, a) ≤ C) :
    envelope K c b s ≠ ⊤ := by
  obtain ⟨C, hC, h⟩ := h
  have he : envelope K c b s ≤ (∑' n : ℕ, b ^ n) * C := by
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (iSup_le (h n)) zero_le)
  apply ne_top_of_le_ne_top _ he
  rw [ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hb).ne') hC

end Envelope

section Payment

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A]

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_restrict (i : ι) : Measurable (restrictState (Θ := Θ) i) :=
  Measurable.of_eval fun j => measurable_pi_apply j.1

omit [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A] in
private theorem welfare_restrict (v : ∀ i, Θ i → A → ℝ) (s : State Θ) (i : ι) (a : A) :
    VCG.welfare (fun j : {j // j ≠ i} => v j.1 (s j.1)) a =
      VCG.othersWelfare (fun j => v j (s j)) i a := by
  classical
  unfold VCG.welfare VCG.othersWelfare
  exact Finset.sum_bij' (fun j _ => j.1)
    (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
    (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem payment_eq_gap (v : ∀ i, Θ i → A → ℝ)
    (N : ∀ i, Kernel (OthersState Θ i × A) (OthersState Θ i)) (δ : ℝ)
    (α : State Θ → A) (β : ∀ i, OthersState Θ i → A) (V : ∀ i, OthersState Θ i → ℝ)
    (s : State Θ) (i : ι) :
    pivotPayment v N δ α β V s i =
      qWelfare (N i) δ (fun z a => VCG.welfare (fun j => v j.1 (z j)) a) (V i)
        (restrictState i s) (β i (restrictState i s)) -
      qWelfare (N i) δ (fun z a => VCG.welfare (fun j => v j.1 (z j)) a) (V i)
        (restrictState i s) (α s) := by
  simp only [pivotPayment, qWelfare, restrictState, welfare_restrict v s i]
  ring

private theorem payment_nonneg (v : ∀ i, Θ i → A → ℝ)
    (N : ∀ i, Kernel (OthersState Θ i × A) (OthersState Θ i)) (δ : ℝ)
    (α : State Θ → A) (β : ∀ i, OthersState Θ i → A) (V : ∀ i, OthersState Θ i → ℝ)
    (hq : ∀ i z a, qWelfare (N i) δ (fun z a => VCG.welfare (fun j => v j.1 (z j)) a) (V i) z a ≤
      qWelfare (N i) δ (fun z a => VCG.welfare (fun j => v j.1 (z j)) a) (V i) z (β i z))
    (s : State Θ) (i : ι) :
    0 ≤ pivotPayment v N δ α β V s i := by
  rw [payment_eq_gap]
  exact sub_nonneg.mpr (hq i _ _)

private theorem flow_eq_difference (v : ∀ i, Θ i → A → ℝ)
    (N : ∀ i, Kernel (OthersState Θ i × A) (OthersState Θ i)) (δ : ℝ)
    (α : State Θ → A) (β : ∀ i, OthersState Θ i → A) (V : ∀ i, OthersState Θ i → ℝ)
    (hq : ∀ i z, V i z = qWelfare (N i) δ
      (fun z a => VCG.welfare (fun j => v j.1 (z j)) a) (V i) z (β i z))
    (i : ι) (s r : State Θ) (hr : restrictState i r = restrictState i s) :
    v i (s i) (α r) - pivotPayment v N δ α β V r i =
      VCG.welfare (fun j => v j (s j)) (α r) - V i (restrictState i s) +
        δ * ∫ y, V i y ∂N i (restrictState i s, α r) := by
  rw [payment_eq_gap, hr, ← hq, qWelfare, VCG.welfare_eq (fun j => v j (s j)) i,
    ← welfare_restrict v s i]
  unfold restrictState
  ring

end Payment

section Project

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A]

private theorem map_restrict_pi (μ : ∀ i, Measure (Θ i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) : (Measure.pi μ).map (restrictState i) = Measure.pi (fun j : {j // j ≠ i} => μ j.1) :=
  (measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd μ (fun j => j ≠ i))).map_eq

omit [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (Θ i)] in
private theorem restrict_surjective (i : ι) [Nonempty (Θ i)] :
    Function.Surjective (restrictState (Θ := Θ) i) := by
  classical
  intro z
  refine ⟨fun j => if h : j = i then h.symm ▸ Classical.arbitrary (Θ i) else z ⟨j, h⟩, ?_⟩
  funext j
  simp [restrictState, j.2]

end Project

section Bound

variable {ι S A : Type*} [Fintype ι] [MeasurableSpace S] [MeasurableSpace A]

private noncomputable def absCost (v : ι → S → A → ℝ) (x : S × A) :=
  ∑ i, ENNReal.ofReal |v i x.1 x.2|

private theorem measurable_absCost (v : ι → S → A → ℝ)
    (hv : ∀ i, Measurable (Function.uncurry (v i))) : Measurable (absCost v) := by
  unfold absCost
  exact Finset.measurable_sum _ fun i _ => (continuous_abs.measurable.comp (hv i)).ennreal_ofReal

private theorem terminal_bounded [Finite A] [Nonempty A] (K : Kernel (S × A) S) [IsMarkovKernel K]
    (v : ι → S → A → ℝ) (hv : ∀ i, Measurable (Function.uncurry (v i))) (s : S)
    (hb : BoundedExpectedFlows K v (Measure.dirac s)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n a, terminalQ K (absCost v) n (s, a) ≤ C := by
  classical
  obtain ⟨C, -, hC⟩ := hb
  refine ⟨∑ _ : ι, ENNReal.ofReal C, by simp [ENNReal.mul_ne_top], fun n a => ?_⟩
  obtain ⟨π, hπ⟩ := realize_terminal K (absCost v) (measurable_absCost v hv) n
  refine (le_iSup (fun b => terminalQ K (absCost v) n (s, b)) a).trans ?_
  rw [hπ s]
  unfold absCost
  rw [lintegral_finsetSum]
  · apply Finset.sum_le_sum
    intro i _
    have h := hC π n i
    have hi := ofReal_integral_eq_lintegral_ofReal h.1.abs (.of_forall (fun x => abs_nonneg _))
    exact hi.ge.trans (ENNReal.ofReal_le_ofReal h.2)
  · intro i _
    exact ((continuous_abs.measurable.comp ((hv i).comp
      (measurable_fst.prodMk measurable_snd.snd))).ennreal_ofReal)

end Bound

section Pullback

variable {S Z A : Type*} [MeasurableSpace S] [MeasurableSpace Z] [MeasurableSpace A] [Finite A]

private theorem terminal_le_project (K : Kernel (S × A) S) (N : Kernel (Z × A) Z)
    (p : S → Z) (hp : Measurable p) (hmap : ∀ s a, (K (s, a)).map p = N (p s, a))
    (c : S × A → ℝ≥0∞) (d : Z × A → ℝ≥0∞) (hd : Measurable d)
    (hcost : ∀ s a, d (p s, a) ≤ c (s, a)) (n : ℕ) (s : S) (a : A) :
    terminalQ N d n (p s, a) ≤ terminalQ K c n (s, a) := by
  induction n generalizing s a with
  | zero => exact hcost s a
  | succ n ih =>
    change (∫⁻ y, ⨆ b, terminalQ N d n (y, b) ∂N (p s, a)) ≤ _
    rw [← hmap, lintegral_map]
    · exact lintegral_mono (fun y => iSup_mono (ih y))
    · exact .iSup (fun b => (measurable_terminalQ N d hd n).comp
        (measurable_id.prodMk measurable_const))
    · exact hp

end Pullback

section Moments

open Filter Topology

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

private theorem marginal_succ (K : Kernel (S × A) S) [IsMarkovKernel K] (π : AllocationPolicy S A)
    (n t : ℕ) (x : History S A t × S) :
    ((periodLaw K π (n + 1) t) x).map Prod.fst =
      ((periodLaw K π n t) x).bind (fun p => K (p.1, p.2.2)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg measurable_fst, Measure.lintegral_bind]
  · exact occupation_step K π g hg n t x
  · exact (K.measurable.comp (measurable_fst.prodMk measurable_snd.snd)).aemeasurable
  · exact hg.aemeasurable

private theorem expected_next (K : Kernel (S × A) S) [IsMarkovKernel K] (π : AllocationPolicy S A)
    (g : S → ℝ) (hg : Measurable g) (n t : ℕ) (x : History S A t × S)
    (hi : Integrable (fun p => g p.1) (periodLaw K π (n + 1) t x)) :
    ∫ p, g p.1 ∂periodLaw K π (n + 1) t x =
      ∫ p, ∫ y, g y ∂K (p.1, p.2.2) ∂periodLaw K π n t x := by
  have h := marginal_succ K π n t x
  have hg' : Integrable g (((periodLaw K π (n + 1) t) x).map Prod.fst) :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).mpr hi
  let η := K.comap (fun p : S × S × A => (p.1, p.2.2)) (by fun_prop)
  rw [← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable, h]
  rw [h] at hg'
  have hi' : Integrable g ((η ∘ₖ periodLaw K π n t) x) := hg'
  exact Kernel.integral_comp hi'

private theorem discount_balance {δ : ℝ} (hδ : 0 ≤ δ) (W F : ℕ → ℝ)
    (hlim : Tendsto (fun n => δ ^ n * W n) atTop (𝓝 0))
    (hF : Summable (fun n => δ ^ n * F n)) (h : ∀ n, F n + δ * W (n + 1) ≤ W n) :
    (∑' n, δ ^ n * F n) ≤ W 0 := by
  have hs (n : ℕ) : ∑ k ∈ Finset.range n, δ ^ k * F k ≤ W 0 - δ ^ n * W n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hn := mul_le_mul_of_nonneg_left (h n) (pow_nonneg hδ n)
      linarith only [ih, hn, mul_add (δ ^ n) (F n) (δ * W (n + 1)),
        mul_assoc (δ ^ n) δ (W (n + 1))]
  simpa using le_of_tendsto_of_tendsto' hF.hasSum.tendsto_sum_nat
    (tendsto_const_nhds.sub hlim) hs

end Moments

section Verification

open Filter Topology

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

private structure Barrier (K : Kernel (S × A) S) (b : ℝ) (D : S → ℝ) : Prop where
  measurable : Measurable D
  nonneg : ∀ s, 0 ≤ D s
  integrable : ∀ s a, Integrable D (K (s, a))
  drift : ∀ s a, b * (∫ y, D y ∂K (s, a)) ≤ D s

private theorem moment_bound (K : Kernel (S × A) S) [IsMarkovKernel K] (π : AllocationPolicy S A)
    {b : ℝ} (hb : 0 < b) {D : S → ℝ} (B : Barrier K b D) (n t : ℕ) (x : History S A t × S) :
    Integrable (fun p => D p.1) (periodLaw K π n t x) ∧
      (∫ p, D p.1 ∂periodLaw K π n t x) ≤ b⁻¹ ^ n * D x.2 := by
  let e := fun s => ENNReal.ofReal (D s)
  have hm : Measurable e := B.measurable.ennreal_ofReal
  have hstep (s : S) (a : A) : (∫⁻ y, e y ∂K (s, a)) ≤ ENNReal.ofReal b⁻¹ * e s := by
    rw [← ofReal_integral_eq_lintegral_ofReal (B.integrable s a) (.of_forall B.nonneg),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
    apply ENNReal.ofReal_le_ofReal
    exact (le_inv_mul_iff₀ hb).mpr (B.drift s a)
  have lin (k : ℕ) : (∫⁻ p, e p.1 ∂periodLaw K π k t x) ≤
      ENNReal.ofReal b⁻¹ ^ k * e x.2 := by
    induction k with
    | zero =>
      rw [period_zero _ _ _ (show Measurable (fun q : S × S × A => e q.1) by fun_prop)]
      simp
    | succ k ih =>
      rw [occupation_step K π e hm]
      calc
        _ ≤ ∫⁻ p, ENNReal.ofReal b⁻¹ * e p.1 ∂periodLaw K π k t x :=
          lintegral_mono (fun p => hstep p.1 p.2.2)
        _ = _ := lintegral_const_mul _ (hm.comp measurable_fst)
        _ ≤ _ := by rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih zero_le
  have hen : ∀ p : S × S × A, ‖D p.1‖ₑ = e p.1 := fun p => by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (B.nonneg _)]
  have hi : Integrable (fun p => D p.1) (periodLaw K π n t x) := by
    refine ⟨(B.measurable.comp measurable_fst).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [hen]
    exact (lin n).trans_lt (ENNReal.mul_lt_top (by finiteness) ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  have h := lin n
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (fun p => B.nonneg p.1)),
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hb.le), ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg (inv_nonneg.mpr hb.le) _)
    (B.nonneg _))).mp h

private theorem flow_bounds (K : Kernel (S × A) S) [IsMarkovKernel K] (π : AllocationPolicy S A)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (hδb : δ < b) {D : S → ℝ} (B : Barrier K b D)
    (t : ℕ) (x : History S A t × S) (f : S × S × A → ℝ) (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L) (h : ∀ n, ∀ᵐ p ∂periodLaw K π n t x, |f p| ≤ L * D p.1) :
    (∀ n, Integrable f (periodLaw K π n t x)) ∧
      Summable (fun n => δ ^ n * ∫ p, |f p| ∂periodLaw K π n t x) ∧
      Summable (fun n => δ ^ n * ∫ p, f p ∂periodLaw K π n t x) := by
  have hM := fun n => moment_bound K π hb B n t x
  have hi (n : ℕ) := ((hM n).1.const_mul L).mono' hf.aestronglyMeasurable (h n)
  have hE (n : ℕ) : (∫ p, |f p| ∂periodLaw K π n t x) ≤ L * (b⁻¹ ^ n * D x.2) := by
    calc
      _ ≤ ∫ p, L * D p.1 ∂periodLaw K π n t x := integral_mono_ae (hi n).abs
        ((hM n).1.const_mul L) (h n)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hM n).2 hL
  have hr : δ * b⁻¹ < 1 := by simpa only [← div_eq_mul_inv, div_lt_one hb] using hδb
  have hS := (summable_geometric_of_lt_one (mul_nonneg hδ (inv_nonneg.mpr hb.le)) hr).mul_right
    (L * D x.2)
  have hsum (f' : ℕ → ℝ) (hf' : ∀ n, |f' n| ≤ L * (b⁻¹ ^ n * D x.2)) :
      Summable fun n => δ ^ n * f' n := by
    apply Summable.of_norm_bounded hS
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ _), mul_pow]
    calc _ ≤ δ ^ n * (L * (b⁻¹ ^ n * D x.2)) := mul_le_mul_of_nonneg_left (hf' n) (pow_nonneg hδ _)
         _ = _ := by ring
  refine ⟨hi, hsum _ (fun n => ?_), hsum _ (fun n => ?_)⟩
  · rw [abs_of_nonneg (integral_nonneg (fun p => abs_nonneg _))]
    exact hE n
  · exact (abs_integral_le_integral_abs).trans (hE n)

end Verification

section PayoffBound

open Filter Topology

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

private theorem verify_payoff (K : Kernel (S × A) S) [IsMarkovKernel K] (π : AllocationPolicy S A)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (hδb : δ < b) {D : S → ℝ} (B : Barrier K b D)
    (t : ℕ) (x : History S A t × S) (f : S × S × A → ℝ) (V : S → ℝ) (hV : Measurable V)
    {L : ℝ} (hL : 0 ≤ L) (hVD : ∀ s, |V s| ≤ L * D s)
    (hfi : ∀ n, Integrable f (periodLaw K π n t x))
    (hsum : Summable (fun n => δ ^ n * ∫ p, f p ∂periodLaw K π n t x))
    (h : ∀ n, ∀ᵐ p ∂periodLaw K π n t x, f p + δ * (∫ y, V y ∂K (p.1, p.2.2)) ≤ V p.1) :
    (∑' n, δ ^ n * ∫ p, f p ∂periodLaw K π n t x) ≤ V x.2 := by
  let μ := fun n => periodLaw K π n t x
  let G := fun n => ∫ p, V p.1 ∂μ n
  have mD (n : ℕ) := moment_bound K π hb B n t x
  have hi (n : ℕ) : Integrable (fun p => V p.1) (μ n) :=
    ((mD n).1.const_mul L).mono' (hV.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun p => hVD p.1)
  have hnext (n : ℕ) := expected_next K π V hV n t x (hi (n + 1))
  have hni (n : ℕ) : Integrable (fun p : S × S × A => ∫ y, V y ∂K (p.1, p.2.2)) (μ n) := by
    have hKmap := marginal_succ K π n t x
    have hVi : Integrable V (((μ (n + 1)).map Prod.fst)) :=
      (integrable_map_measure hV.aestronglyMeasurable measurable_fst.aemeasurable).mpr (hi _)
    change Integrable V (((periodLaw K π (n + 1) t) x).map Prod.fst) at hVi
    rw [hKmap] at hVi
    let η := K.comap (fun p : S × S × A => (p.1, p.2.2)) (by fun_prop)
    change Integrable V ((η ∘ₖ periodLaw K π n t) x) at hVi
    exact hVi.integral_comp
  have hG (n : ℕ) : |G n| ≤ L * (b⁻¹ ^ n * D x.2) := by
    refine (abs_integral_le_integral_abs (μ := μ n) (f := fun p => V p.1)).trans ?_
    calc
      _ ≤ ∫ p, L * D p.1 ∂μ n := integral_mono (hi n).abs ((mD n).1.const_mul L) (fun p => hVD p.1)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (mD n).2 hL
  have hr : δ * b⁻¹ < 1 := by simpa only [← div_eq_mul_inv, div_lt_one hb] using hδb
  have hlim : Tendsto (fun n => δ ^ n * G n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => (δ * b⁻¹) ^ n * (L * D x.2))
    · apply Filter.Eventually.of_forall
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ _), mul_pow]
      calc _ ≤ δ ^ n * (L * (b⁻¹ ^ n * D x.2)) := mul_le_mul_of_nonneg_left (hG n) (pow_nonneg hδ _)
           _ = _ := by ring
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hδ (inv_nonneg.mpr hb.le))
        hr).mul_const (L * D x.2)
  have hV0 : G 0 = V x.2 := by
    suffices he : (μ 0).map Prod.fst = Measure.dirac x.2 by
      dsimp [G]
      rw [← integral_map measurable_fst.aemeasurable hV.aestronglyMeasurable, he,
        integral_dirac' _ _ hV.stronglyMeasurable]
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg measurable_fst, lintegral_dirac' _ hg,
      period_zero K π _ (by fun_prop)]
    simp
  rw [← hV0]
  apply discount_balance hδ G _ hlim hsum
  intro n
  change _ + δ * (∫ p, V p.1 ∂periodLaw K π (n + 1) t x) ≤ _
  rw [hnext n, ← integral_const_mul, ← integral_add (hfi n) ((hni n).const_mul δ)]
  exact integral_mono_ae ((hfi n).add ((hni n).const_mul δ)) (hi n) (h n)

end PayoffBound

section BuildBarrier

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Finite A]

private theorem envelope_barrier (K : Kernel (S × A) S) (c : S × A → ℝ≥0∞) (hc : Measurable c)
    {b : ℝ} (hb : 0 < b) (hfin : ∀ s, envelope K c (ENNReal.ofReal b) s ≠ ⊤) :
    let D := fun s => (envelope K c (ENNReal.ofReal b) s).toReal
    Barrier K b D ∧ ∀ s a, (c (s, a)).toReal + b * (∫ y, D y ∂K (s, a)) ≤ D s := by
  let E := envelope K c (ENNReal.ofReal b)
  have hm : Measurable E := measurable_envelope K c hc _
  have he (s : S) (a : A) : c (s, a) + ENNReal.ofReal b * (∫⁻ y, E y ∂K (s, a)) < ⊤ :=
    (envelope_drift K c hc _ s a).trans_lt (hfin s).lt_top
  have hi (s : S) (a : A) : (∫⁻ y, E y ∂K (s, a)) ≠ ⊤ := by
    intro h
    have hne := (he s a).ne
    simp [h, ENNReal.ofReal_ne_zero_iff.mpr hb] at hne
  have hreal (s : S) (a : A) : (c (s, a)).toReal + b * (∫ y, (E y).toReal ∂K (s, a)) ≤
      (E s).toReal := by
    have h := ENNReal.toReal_mono (hfin s) (envelope_drift K c hc (ENNReal.ofReal b) s a)
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top (he s a).ne (le_add_right le_rfl))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hi s a)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hb.le] at h
    rw [integral_toReal hm.aemeasurable (.of_forall fun y => (hfin y).lt_top)]
    exact h
  refine ⟨⟨hm.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, fun s a => ?_, fun s a => ?_⟩,
    hreal⟩
  · exact (integrable_toReal_iff hm.aemeasurable (.of_forall hfin)).mpr (hi s a)
  · exact (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (hreal s a)

end BuildBarrier

section Attainment

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

private theorem period_support (K : Kernel (S × A) S) [IsMarkovKernel K] (π : AllocationPolicy S A)
    (P : S × S × A → Prop) (hP : MeasurableSet {p | P p})
    (hp : ∀ t (x : History S A t × S), ∀ᵐ ra ∂π.kernel t x, P (x.2, ra))
    (n t : ℕ) (x : History S A t × S) : ∀ᵐ p ∂periodLaw K π n t x, P p := by
  classical
  let g := {p | ¬P p}.indicator (fun _ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hP.compl
  have key (k t : ℕ) (x : History S A t × S) : (∫⁻ p, g p ∂periodLaw K π k t x) = 0 := by
    induction k generalizing t with
    | zero =>
      rw [period_zero K π g hg, lintegral_eq_zero_iff
        (show Measurable (fun ra : S × A => g (x.2, ra)) by fun_prop)]
      filter_upwards [hp t x] with ra hra
      simp [g, hra]
    | succ k ih =>
      rw [periodLaw, Kernel.lintegral_comp _ _ _ hg]
      simp only [ih, lintegral_zero]
  filter_upwards [(lintegral_eq_zero_iff hg).mp (key n t x)] with p h
  by_contra hh
  simp [g, hh] at h

private theorem stationary_support [MeasurableSingletonClass A] (K : Kernel (S × A) S)
    [IsMarkovKernel K] (α : S → A) (hα : Measurable α) [Countable A] (n t : ℕ)
    (x : History S A t × S) :
    ∀ᵐ p ∂periodLaw K (stationaryPolicy α hα) n t x, p.2.2 = α p.1 := by
  apply period_support K (stationaryPolicy α hα) (fun p => p.2.2 = α p.1)
    (measurableSet_eq_fun measurable_snd.snd (hα.comp measurable_fst))
  intro t y
  change ∀ᵐ ra ∂Measure.dirac (y.2, α y.2), ra.2 = α y.2
  rw [ae_dirac_iff (measurableSet_eq_fun measurable_snd measurable_const)]

private theorem verify_payoff_eq (K : Kernel (S × A) S) [IsMarkovKernel K]
    (π : AllocationPolicy S A)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (hδb : δ < b) {D : S → ℝ} (B : Barrier K b D)
    (t : ℕ) (x : History S A t × S) (f : S × S × A → ℝ) (V : S → ℝ) (hV : Measurable V)
    {L : ℝ} (hL : 0 ≤ L) (hVD : ∀ s, |V s| ≤ L * D s)
    (hfi : ∀ n, Integrable f (periodLaw K π n t x))
    (hsum : Summable (fun n => δ ^ n * ∫ p, f p ∂periodLaw K π n t x))
    (h : ∀ n, ∀ᵐ p ∂periodLaw K π n t x, f p + δ * (∫ y, V y ∂K (p.1, p.2.2)) = V p.1) :
    (∑' n, δ ^ n * ∫ p, f p ∂periodLaw K π n t x) = V x.2 := by
  refine le_antisymm (verify_payoff K π hb hδ hδb B t x f V hV hL hVD hfi hsum
    (fun n => (h n).mono fun _ hx => hx.le)) ?_
  have hn := verify_payoff K π hb hδ hδb B t x (fun p => -f p) (fun y => -V y)
    hV.neg hL (fun y => by simpa only [abs_neg] using hVD y) (fun n => (hfi n).neg)
    (by simpa only [integral_neg, mul_neg] using hsum.neg) (fun n => (h n).mono fun p hp => by
      simp only [integral_neg, mul_neg, ← neg_add, neg_le_neg_iff]; exact hp.ge)
  simpa only [integral_neg, mul_neg, tsum_neg, neg_le_neg_iff] using hn

private theorem optimal_of_barrier [Finite A] [Nonempty A] [MeasurableSingletonClass A]
    (K : Kernel (S × A) S) [IsMarkovKernel K] {δ b : ℝ} (hδ : 0 ≤ δ) (hδb : δ < b)
    (w : S → A → ℝ) (hw : Measurable (Function.uncurry w)) (D : S → ℝ) (B : Barrier K b D)
    (hbar : ∀ s a, |w s a| + δ * (∫ y, D y ∂K (s, a)) ≤ D s) :
    let W := optimalWelfare K δ w
    Measurable W ∧ (∀ s, |W s| ≤ D s) ∧ (∀ s a, Integrable W (K (s, a))) ∧
      ∃ α : S → A, ∃ hα : Measurable α, (∀ s, W s = qWelfare K δ w W s (α s) ∧
        ∀ a, qWelfare K δ w W s a ≤ W s) ∧ (∀ t h s, discountedUtility K δ
          (stationaryPolicy α hα) (fun s _ a => w s a) t h s = W s) := by
  obtain ⟨V, hm, hV, α, hα, hq⟩ := bellman_between_barriers K δ hδ w hw D B.measurable
    B.nonneg B.integrable hbar
  let f := fun p : S × S × A => w p.1 p.2.2
  have hf : Measurable f := hw.comp (measurable_fst.prodMk measurable_snd.snd)
  have hwD (s a) : |w s a| ≤ D s := (le_add_of_nonneg_right (mul_nonneg hδ
    (integral_nonneg B.nonneg))).trans (hbar s a)
  have bound (π : AllocationPolicy S A) (t) (x : History S A t × S) :=
    flow_bounds K π (hδ.trans_lt hδb) hδ hδb B t x f hf (L := 1) zero_le_one
      (fun _ => .of_forall fun p => by simpa only [one_mul] using hwD p.1 p.2.2)
  have upper (π : AllocationPolicy S A) (s : S) : discountedUtility K δ π
      (fun s _ a => w s a) 0 Fin.elim0 s ≤ V s := by
    apply verify_payoff K π (hδ.trans_lt hδb) hδ hδb B 0 (Fin.elim0, s) f V hm zero_le_one
      (fun y => by simpa only [one_mul] using hV y) (bound π 0 _).1 (bound π 0 _).2.2
    exact fun _ => .of_forall fun p => (hq p.1).2 p.2.2
  have heq (t) (h : History S A t) (s : S) : discountedUtility K δ (stationaryPolicy α hα)
      (fun s _ a => w s a) t h s = V s := by
    let π := stationaryPolicy α hα
    apply verify_payoff_eq K π (hδ.trans_lt hδb) hδ hδb B t (h, s) f V hm zero_le_one
      (fun y => by simpa only [one_mul] using hV y) (bound π t _).1 (bound π t _).2.2
    intro n
    filter_upwards [stationary_support K α hα n t (h, s)] with p hp
    change qWelfare K δ w V p.1 p.2.2 = V p.1
    rw [hp, ← (hq p.1).1]
  have hwv : optimalWelfare K δ w = V := by
    funext s
    let π := stationaryPolicy α hα
    have mem : V s ∈ {r | ∃ ρ : AllocationPolicy S A,
        r = discountedUtility K δ ρ (fun s _ a => w s a) 0 Fin.elim0 s} :=
      ⟨π, (heq 0 Fin.elim0 s).symm⟩
    unfold optimalWelfare
    apply IsGreatest.csSup_eq
    refine ⟨mem, ?_⟩
    rintro _ ⟨ρ, rfl⟩
    exact upper ρ s
  dsimp only
  rw [hwv]
  exact ⟨hm, hV, fun s a => (B.integrable s a).mono' hm.aestronglyMeasurable (.of_forall hV),
    α, hα, hq, heq⟩

end Attainment

section Reports

variable {ι A : Type*} {Θ : ι → Type*} [Finite ι] [DecidableEq ι]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
  [∀ i, MeasurableSpace (Θ i)] [∀ i, StandardBorelSpace (Θ i)]

private theorem reporting_support (K : Kernel (State Θ × A) (State Θ)) [IsMarkovKernel K]
    (α : State Θ → A) (hα : Measurable α) (i : ι) (σ : ReportingStrategy (A := A) Θ i)
    (n t : ℕ) (x : History (State Θ) A t × State Θ) :
    ∀ᵐ p ∂periodLaw K (reportingPolicy α hα i σ) n t x,
      restrictState i p.2.1 = restrictState i p.1 ∧ p.2.2 = α p.2.1 := by
  let P := fun p : State Θ × State Θ × A => restrictState i p.2.1 = restrictState i p.1 ∧
    p.2.2 = α p.2.1
  have hm : MeasurableSet {p | P p} := (measurableSet_eq_fun ((measurable_restrict i).comp
    measurable_snd.fst) ((measurable_restrict i).comp measurable_fst)).inter
      (measurableSet_eq_fun measurable_snd.snd (hα.comp measurable_snd.fst))
  apply period_support K _ P hm
  intro t y
  let k := (σ.kernel t).comap (privateView i t) (by unfold privateView; fun_prop)
  let upd := fun q : (History (State Θ) A t × State Θ) × Θ i => Function.update q.1.2 i q.2
  have hu : Measurable upd := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · subst j; simp only [upd, Function.update_self]; fun_prop
    · simp only [upd, Function.update_of_ne h]; fun_prop
  change ∀ᵐ ra ∂((Kernel.id.prod k).map (fun q => (upd q, α (upd q)))) y, P (y.2, ra)
  have : IsMarkovKernel (σ.kernel t) := σ.markov t
  have hpair : Measurable (fun q => (upd q, α (upd q))) := hu.prodMk (hα.comp hu)
  have : IsMarkovKernel k := inferInstanceAs (IsMarkovKernel ((σ.kernel t).comap _ _))
  rw [Kernel.map_apply _ hpair, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hpair (show Measurable (Prod.mk y : Θ i → _) by fun_prop)]
  apply (ae_map_iff (by fun_prop) (hm.preimage (measurable_const.prodMk measurable_id))).mpr
  exact .of_forall fun r => ⟨funext fun j => Function.update_of_ne j.property _ _, rfl⟩

omit [Finite ι] [Finite A] [MeasurableSingletonClass A] [∀ i, StandardBorelSpace (Θ i)] in
private theorem truthful_policy_eq (α : State Θ → A) (hα : Measurable α) (i : ι) :
    reportingPolicy α hα i (truthful i) = stationaryPolicy α hα := by
  have ext_policy (π ρ : AllocationPolicy (State Θ) A) (h : π.kernel = ρ.kernel) : π = ρ := by
    cases π; cases ρ; congr 1
  apply ext_policy
  funext t
  apply Kernel.ext
  intro y
  let upd := fun q : (History (State Θ) A t × State Θ) × Θ i => Function.update q.1.2 i q.2
  have hu : Measurable upd := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · subst j; simp only [upd, Function.update_self]; fun_prop
    · simp only [upd, Function.update_of_ne h]; fun_prop
  have hpair : Measurable (fun q => (upd q, α (upd q))) := hu.prodMk (hα.comp hu)
  change ((Kernel.id.prod (((truthful (A := A) i).kernel t).comap (privateView i t) _)).map
    (fun q => (upd q, α (upd q)))) y = Measure.dirac (y.2, α y.2)
  have : IsMarkovKernel ((truthful (Θ := Θ) (A := A) i).kernel t) := (truthful i).markov t
  rw [Kernel.map_apply _ hpair, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply,
    Measure.dirac_prod]
  change Measure.map _ (Measure.map (Prod.mk y) (Measure.dirac (y.2 i))) = _
  rw [Measure.map_dirac' (show Measurable (Prod.mk y : Θ i → _) by fun_prop),
    Measure.map_dirac' hpair]
  simp [upd]

end Reports

section Welfare

variable {I S A : Type*} [Fintype I] [MeasurableSpace S] [MeasurableSpace A] [Finite A]
  [Nonempty A] [MeasurableSingletonClass A]

private theorem welfare_certificate (K : Kernel (S × A) S) [IsMarkovKernel K]
    (v : I → S → A → ℝ) (hv : ∀ i, Measurable (Function.uncurry (v i))) {b δ : ℝ}
    (hδ : 0 ≤ δ) (hδb : δ < b) (hb : b < 1)
    (hbound : ∀ s, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n a, terminalQ K (absCost v) n (s, a) ≤ C) :
    let w := fun s a => VCG.welfare (fun i => v i s) a
    let W := optimalWelfare K δ w
    let D := fun s => (envelope K (absCost v) (ENNReal.ofReal b) s).toReal
    Barrier K b D ∧ Measurable W ∧ (∀ s, |W s| ≤ D s) ∧ (∀ s a, |w s a| ≤ D s) ∧
      (∀ s a, Integrable W (K (s, a))) ∧ ∃ α : S → A, ∃ hα : Measurable α,
        (∀ s, W s = qWelfare K δ w W s (α s) ∧ ∀ a, qWelfare K δ w W s a ≤ W s) ∧
        ∀ t h s, discountedUtility K δ (stationaryPolicy α hα)
          (fun s _ a => w s a) t h s = W s := by
  classical
  let w := fun s a => VCG.welfare (fun i => v i s) a
  have hw : Measurable (Function.uncurry w) := Finset.measurable_sum _ fun i _ => hv i
  have hfin (s : S) := envelope_ne_top K (absCost v) (b := ENNReal.ofReal b)
    (ENNReal.ofReal_lt_one.mpr hb) s (hbound s)
  obtain ⟨B, hD⟩ := envelope_barrier K (absCost v) (measurable_absCost v hv) (hδ.trans_lt hδb) hfin
  have hcost (s : S) (a : A) : |w s a| ≤ (absCost v (s, a)).toReal := by
    unfold absCost
    rw [ENNReal.toReal_sum (by simp)]
    simpa only [w, VCG.welfare, ENNReal.toReal_ofReal (abs_nonneg _)] using
      (Finset.abs_sum_le_sum_abs (fun i => v i s a) Finset.univ :
        |∑ i, v i s a| ≤ ∑ i, |v i s a|)
  have hbar (s : S) (a : A) : |w s a| + δ * _ ≤ _ := (add_le_add (hcost s a)
    (mul_le_mul_of_nonneg_right hδb.le (integral_nonneg B.nonneg))).trans (hD s a)
  obtain ⟨hm, hW, hi, rest⟩ := optimal_of_barrier K hδ hδb w hw _ B hbar
  exact ⟨B, hm, hW, fun s a => (le_add_of_nonneg_right
    (mul_nonneg hδ (integral_nonneg B.nonneg))).trans (hbar s a), hi, rest⟩

end Welfare

private theorem dynamicPivot_periodicExPost_pointwise
    {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Finite A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [∀ i, MeasurableSpace (Θ i)] [∀ i, StandardBorelSpace (Θ i)] [∀ i, Nonempty (Θ i)]
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (v : ∀ i, Θ i → A → ℝ) (hv : ∀ i, Measurable (fun x : Θ i × A => v i x.1 x.2))
    (F : ∀ i, Kernel (Θ i × A) (Θ i)) [∀ i, IsMarkovKernel (F i)]
    (K : Kernel (State Θ × A) (State Θ)) [IsMarkovKernel K]
    (hK : ∀ s a, K (s, a) = Measure.pi (fun i => F i (s i, a)))
    (N : ∀ i, Kernel (OthersState Θ i × A) (OthersState Θ i))
    [∀ i, IsMarkovKernel (N i)]
    (hN : ∀ i z a, N i (z, a) = Measure.pi (fun j : {j // j ≠ i} => F j.1 (z j, a)))
    (hbounded : ∀ s, BoundedExpectedFlows K (fun i s a => v i (s i) a) (Measure.dirac s)) :
    let w := fun s a => VCG.welfare (fun i => v i (s i)) a
    let wWithout := fun i (z : OthersState Θ i) a => VCG.welfare (fun j => v j.1 (z j)) a
    let W := optimalWelfare K δ w
    let WWithout := fun i => optimalWelfare (N i) δ (wWithout i)
    Measurable W ∧ (∀ i, Measurable (WWithout i)) ∧
    (∀ s a, Integrable W (K (s, a))) ∧
    (∀ i z a, Integrable (WWithout i) (N i (z, a))) ∧
    ∃ (α : State Θ → A) (hα : Measurable α)
      (αWithout : ∀ i, OthersState Θ i → A) (hαWithout : ∀ i, Measurable (αWithout i)),
    let p := pivotPayment v N δ α αWithout WWithout
    let u := fun i s r a => v i (s i) a - p r i
    let out := fun i s => αWithout i (restrictState i s)
    let outFlow := fun i s (_ : State Θ) a => v i (s i) a
    (∀ s, W s = qWelfare K δ w W s (α s) ∧
      ∀ a, qWelfare K δ w W s a ≤ W s) ∧
    (∀ i z, WWithout i z = qWelfare (N i) δ (wWithout i) (WWithout i) z (αWithout i z) ∧
      ∀ a, qWelfare (N i) δ (wWithout i) (WWithout i) z a ≤ WWithout i z) ∧
    (∀ s, discountedUtility K δ (stationaryPolicy α hα) (fun s _ a => w s a)
      0 Fin.elim0 s = W s) ∧
    (∀ i z, discountedUtility (N i) δ (stationaryPolicy (αWithout i) (hαWithout i))
      (fun z _ a => wWithout i z a) 0 Fin.elim0 z = WWithout i z) ∧
    (∀ s i, 0 ≤ p s i) ∧
    (∀ i t h s (σ : ReportingStrategy (A := A) Θ i),
      (∀ n, Integrable (fun x : State Θ × State Θ × A => u i x.1 x.2.1 x.2.2)
        (periodLaw K (reportingPolicy α hα i σ) n t (h, s))) ∧
      Summable (fun n => δ ^ n * expectedFlow K (reportingPolicy α hα i σ)
        (fun s r a => |u i s r a|) n t h s)) ∧
    (∀ i t h s, discountedUtility K δ (reportingPolicy α hα i (truthful i)) (u i) t h s =
      W s - WWithout i (restrictState i s)) ∧
    (∀ i t h s (σ : ReportingStrategy (A := A) Θ i),
      discountedUtility K δ (reportingPolicy α hα i σ) (u i) t h s ≤
        discountedUtility K δ (reportingPolicy α hα i (truthful i)) (u i) t h s) ∧
    (∀ i t h s, discountedUtility K δ
      (stationaryPolicy (out i) ((hαWithout i).comp (by
        apply Measurable.of_eval
        intro j
        exact measurable_pi_apply j.1))) (outFlow i) t h s ≤
      discountedUtility K δ (reportingPolicy α hα i (truthful i)) (u i) t h s) := by
  classical
  let b := (δ + 1) / 2
  have hδb : δ < b := by dsimp [b]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  let g := fun i (s : State Θ) a => v i (s i) a
  let gi := fun i (j : {j // j ≠ i}) (z : OthersState Θ i) a => v j.1 (z j) a
  let w := fun s a => VCG.welfare (fun i => g i s) a
  let wi := fun i z a => VCG.welfare (fun j => gi i j z) a
  let W := optimalWelfare K δ w
  let Z := fun i => optimalWelfare (N i) δ (wi i)
  let D := fun s => (envelope K (absCost g) (ENNReal.ofReal b) s).toReal
  let Di := fun i z => (envelope (N i) (absCost (gi i)) (ENNReal.ofReal b) z).toReal
  have hg (i) : Measurable (Function.uncurry (g i)) := (hv i).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  have hgi (i) (j : {j // j ≠ i}) : Measurable (Function.uncurry (gi i j)) := by
    exact (hv j.1).comp (show Measurable (fun x : OthersState Θ i × A => (x.1 j, x.2)) by
      fun_prop)
  have hbound (s) := terminal_bounded K g hg s (hbounded s)
  have hmap (i) (s : State Θ) (a : A) :
      (K (s, a)).map (restrictState i) = N i (restrictState i s, a) := by
    rw [hK, hN]
    exact map_restrict_pi (fun j => F j (s j, a)) i
  have hle (i) (n : ℕ) (s : State Θ) (a : A) := terminal_le_project K (N i) (restrictState i)
    (measurable_restrict i) (hmap i) (absCost g) (absCost (gi i)) (measurable_absCost _ (hgi i))
    (fun s a => by
      unfold absCost
      change (∑ j : {j // j ≠ i}, ENNReal.ofReal |v j.1 (s j.1) a|) ≤
        ∑ j, ENNReal.ofReal |v j (s j) a|
      rw [← Finset.sum_subtype (Finset.univ.erase i) (by simp)
        (fun j => ENNReal.ofReal |v j (s j) a|)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => zero_le)) n s a
  have hbi i (z : OthersState Θ i) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ n a, terminalQ (N i) (absCost (gi i)) n (z, a) ≤ C := by
    obtain ⟨s, rfl⟩ := restrict_surjective (Θ := Θ) i z
    obtain ⟨C, hC, h⟩ := hbound s
    exact ⟨C, hC, fun n a => (hle i n s a).trans (h n a)⟩
  have hbb : ENNReal.ofReal b < 1 := ENNReal.ofReal_lt_one.mpr hb
  have hdsub (i) (s : State Θ) : Di i (restrictState i s) ≤ D s :=
    ENNReal.toReal_mono (envelope_ne_top K (absCost g) hbb s (hbound s))
      (tsum_le_tsum fun n => mul_le_mul_of_nonneg_left (iSup_mono (hle i n s)) zero_le)
  obtain ⟨B, hmW, hWD, hwD, hIW, α, hα, hq, hstat⟩ :=
    welfare_certificate K g hg hδ0.le hδb hb hbound
  have cert i := welfare_certificate (N i) (gi i) (hgi i) hδ0.le hδb hb (hbi i)
  let Bi := fun i => (cert i).1
  have hmZ := fun i => (cert i).2.1
  have hZD := fun i => (cert i).2.2.1
  have hwiD := fun i => (cert i).2.2.2.1
  have hIZ := fun i => (cert i).2.2.2.2.1
  choose β hβ hopt using fun i => (cert i).2.2.2.2.2
  have hqi := fun i => (hopt i).1
  have hstati := fun i => (hopt i).2
  let p := pivotPayment v N δ α β Z
  let u := fun i (y : State Θ × State Θ × A) => v i (y.1 i) y.2.2 - p y.2.1 i
  let U := fun i s => W s - Z i (restrictState i s)
  have hmU i : Measurable (U i) := hmW.sub ((hmZ i).comp (measurable_restrict i))
  have hUD i s : |U i s| ≤ 2 * D s := by
    calc _ ≤ |W s| + |Z i (restrictState i s)| := abs_sub _ _
         _ ≤ D s + D s := add_le_add (hWD s) ((hZD i _).trans (hdsub i s))
         _ = _ := by ring
  have hp i s : 0 ≤ p s i := payment_nonneg v N δ α β Z
    (fun i z a => ((hqi i z).2 a).trans_eq (hqi i z).1) s i
  have hUstep i s a : (∫ y, U i y ∂K (s, a)) = (∫ y, W y ∂K (s, a)) -
      ∫ z, Z i z ∂N i (restrictState i s, a) := by
    have hm := hmap i s a
    have hi := hIZ i (restrictState i s) a
    rw [← hm] at hi ⊢
    rw [integral_map (measurable_restrict i).aemeasurable (hmZ i).aestronglyMeasurable]
    exact integral_sub (hIW s a) ((integrable_map_measure (hmZ i).aestronglyMeasurable
      (measurable_restrict i).aemeasurable).mp hi)
  have hcb i z a : |δ * ∫ y, Z i y ∂N i (z, a)| ≤ Di i z := by
    rw [abs_mul, abs_of_nonneg hδ0.le]
    exact (mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans
      (integral_mono (hIZ i z a).abs ((Bi i).integrable z a) (hZD i))) hδ0.le).trans
      ((mul_le_mul_of_nonneg_right hδb.le (integral_nonneg (Bi i).nonneg)).trans ((Bi i).drift z a))
  have hmu i : Measurable (u i) := by
    have hm (a : State Θ → A) (ha : Measurable a) : Measurable (fun r =>
      qWelfare (N i) δ (wi i) (Z i) (restrictState i r) (a r)) := by
      have hw : Measurable (Function.uncurry (wi i)) := Finset.measurable_sum _ (fun j _ => hgi i j)
      have hI : Measurable (fun za => ∫ y, Z i y ∂N i za) := by
        exact (hmZ i).stronglyMeasurable.integral_kernel.measurable
      exact (hw.comp ((measurable_restrict i).prodMk ha)).add
        (measurable_const.mul (hI.comp ((measurable_restrict i).prodMk ha)))
    have he (r : State Θ) := payment_eq_gap v N δ α β Z r i
    change Measurable (fun y : State Θ × State Θ × A => v i (y.1 i) y.2.2 - p y.2.1 i)
    simp only [p, he]
    exact ((hv i).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      measurable_snd.snd)).sub
      (((hm _ ((hβ i).comp (measurable_restrict i))).sub (hm α hα)).comp measurable_snd.fst)
  have hflow i (s r : State Θ) (a : A) (hr : restrictState i r = restrictState i s)
      (ha : a = α r) :
      u i (s, r, a) = w s a - Z i (restrictState i s) +
        δ * ∫ y, Z i y ∂N i (restrictState i s, a) :=
    ha ▸ flow_eq_difference v N δ α β Z (fun i z => (hqi i z).1) i s r hr
  have hbflow i (s r : State Θ) (a : A) (hr : restrictState i r = restrictState i s)
      (ha : a = α r) :
      |u i (s, r, a)| ≤ 3 * D s := by
    rw [hflow i s r a hr ha]
    have ht := abs_add_le (w s a - Z i (restrictState i s))
      (δ * ∫ y, Z i y ∂N i (restrictState i s, a))
    linarith [abs_sub (w s a) (Z i (restrictState i s)), hwD s a,
      hZD i (restrictState i s), hdsub i s, hcb i (restrictState i s) a]
  have hutil i t (x : History (State Θ) A t × State Θ) (σ : ReportingStrategy (A := A) Θ i) :=
    flow_bounds K (reportingPolicy α hα i σ) (hδ0.trans hδb) hδ0.le hδb B t x (u i) (hmu i)
      (L := 3) (by norm_num) (fun n => (reporting_support K α hα i σ n t x).mono fun y hy =>
        hbflow i y.1 y.2.1 y.2.2 hy.1 hy.2)
  have heval i (s r : State Θ) a (hr : restrictState i r = restrictState i s) (ha : a = α r) :
      u i (s, r, a) + δ * (∫ y, U i y ∂K (s, a)) =
        qWelfare K δ w W s a - Z i (restrictState i s) := by
    rw [hflow i s r a hr ha, hUstep, qWelfare]; ring
  have htruth i t (h : History (State Θ) A t) s : discountedUtility K δ
      (reportingPolicy α hα i (truthful i)) (fun s r a => u i (s, r, a)) t h s = U i s := by
    let π := reportingPolicy α hα i (truthful i)
    have hbound := hutil i t (h, s) (truthful i)
    apply verify_payoff_eq K π (hδ0.trans hδb) hδ0.le hδb B t (h, s) (u i) (U i)
      (hmU i) (by norm_num : (0 : ℝ) ≤ 2) (hUD i) hbound.1 hbound.2.2
    intro n
    have he := stationary_support K α hα n t (h, s)
    rw [← truthful_policy_eq α hα i] at he
    filter_upwards [reporting_support K α hα i (truthful i) n t (h, s), he] with y hy hy'
    rw [heval _ _ _ _ hy.1 hy.2, hy', ← (hq y.1).1]
  refine ⟨hmW, hmZ, hIW, hIZ, α, hα, β, hβ, hq, hqi, fun s => hstat 0 Fin.elim0 s,
    fun i z => hstati i 0 Fin.elim0 z, fun s i => hp i s, fun i t h s σ =>
    ⟨(hutil i t (h, s) σ).1, (hutil i t (h, s) σ).2.1⟩, htruth, ?_, ?_⟩
  · intro i t h s σ
    rw [htruth]
    have hbound := hutil i t (h, s) σ
    apply verify_payoff K (reportingPolicy α hα i σ) (hδ0.trans hδb) hδ0.le hδb B t (h, s)
      (u i) (U i) (hmU i) (by norm_num : (0 : ℝ) ≤ 2) (hUD i) hbound.1 hbound.2.2
    intro n
    filter_upwards [reporting_support K α hα i σ n t (h, s)] with y hy
    rw [heval _ _ _ _ hy.1 hy.2]
    exact sub_le_sub_right ((hq y.1).2 y.2.2) _
  · intro i t h s
    rw [htruth]
    let a := fun s => β i (restrictState i s)
    have ha : Measurable a := (hβ i).comp (measurable_restrict i)
    let f := fun y : State Θ × State Θ × A => v i (y.1 i) y.2.2
    have hf : Measurable f := (hg i).comp (measurable_fst.prodMk measurable_snd.snd)
    have hfi (y : State Θ × State Θ × A) : |f y| ≤ 2 * D y.1 := by
      have hsplit := VCG.welfare_eq (fun j => v j (y.1 j)) i y.2.2
      rw [← welfare_restrict v y.1 i] at hsplit
      have he : f y = w y.1 y.2.2 - wi i (restrictState i y.1) y.2.2 := by
        change w y.1 y.2.2 = f y + wi i (restrictState i y.1) y.2.2 at hsplit
        linarith
      rw [he]
      linarith [abs_sub (w y.1 y.2.2) (wi i (restrictState i y.1) y.2.2), hwD y.1 y.2.2,
        hwiD i (restrictState i y.1) y.2.2, hdsub i y.1]
    have hi := flow_bounds K (stationaryPolicy a ha) (hδ0.trans hδb) hδ0.le hδb B t (h, s) f hf
      (L := 2) (by norm_num) (fun _ => .of_forall hfi)
    apply verify_payoff K (stationaryPolicy a ha) (hδ0.trans hδb) hδ0.le hδb B t (h, s) f (U i)
      (hmU i) (by norm_num : (0 : ℝ) ≤ 2) (hUD i) hi.1 hi.2.2
    intro n
    filter_upwards [stationary_support K a ha n t (h, s)] with y hy
    have hsplit := VCG.welfare_eq (fun j => v j (y.1 j)) i y.2.2
    rw [← welfare_restrict v y.1 i] at hsplit
    change w y.1 y.2.2 = f y + wi i (restrictState i y.1) y.2.2 at hsplit
    have hfull := (hq y.1).2 y.2.2
    have hrest := (hqi i (restrictState i y.1)).1
    change Z i (restrictState i y.1) =
      qWelfare (N i) δ (wi i) (Z i) (restrictState i y.1) (a y.1) at hrest
    rw [← hy] at hrest
    rw [hUstep, mul_sub]
    unfold qWelfare at hfull hrest
    change _ ≤ W y.1 - Z i (restrictState i y.1)
    linarith only [hsplit, hfull, hrest]

-- The public statement fixes a Fintype instance; only finiteness is needed in the proof.
set_option linter.unusedFintypeInType false in
set_option linter.unusedVariables false in
/-- **Dynamic pivot mechanism** (Bergemann and Valimaki, *The Dynamic Pivot Mechanism*,
Econometrica, 2010; Parkes and Singh, *An MDP-Based Approach to Online Mechanism Design*,
2003; Parkes, *Online Mechanisms*, in *Algorithmic Game Theory*, 2007).

There are finitely many agents, a finite nonempty set of allocations, a discount factor
`0 < δ < 1`, and nonempty standard Borel private state spaces. Priors and
allocation-dependent Markov kernels are fixed, common-knowledge data. The product equations
express independence. Expected absolute value flows are uniformly
bounded over periods and policies for the independent prior and for each starting profile;
the bound may depend on that profile. Valuations need not be uniformly bounded over states.
Measurability is the usual condition needed to define the stochastic model and its integrals.

Optimal welfare is the supremum of expected discounted welfare over full-information
behavioral policies. Efficient stationary policies attain it and solve the integral Bellman
equations.

Payments use reports, while transitions and value flows use actual states. At every history
and actual current profile, truthfulness against truthful opponents is optimal among all
measurable behavioral reporting strategies, and its utility is marginal welfare. Permanent
opt-out runs the efficient policy for the remaining agents and charges no payment. Its own
value stream need not be zero; participation compares against that stream. -/
@[nolint unusedArguments] -- `prior` and `hboundedPrior` keep the frozen statement's hypotheses
theorem dynamicPivot_periodicExPost
    {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [∀ i, MeasurableSpace (Θ i)] [∀ i, StandardBorelSpace (Θ i)] [∀ i, Nonempty (Θ i)]
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (v : ∀ i, Θ i → A → ℝ) (hv : ∀ i, Measurable (fun x : Θ i × A => v i x.1 x.2))
    (F : ∀ i, Kernel (Θ i × A) (Θ i)) [∀ i, IsMarkovKernel (F i)]
    (K : Kernel (State Θ × A) (State Θ)) [IsMarkovKernel K]
    (hK : ∀ s a, K (s, a) = Measure.pi (fun i => F i (s i, a)))
    (N : ∀ i, Kernel (OthersState Θ i × A) (OthersState Θ i))
    [∀ i, IsMarkovKernel (N i)]
    (hN : ∀ i z a, N i (z, a) = Measure.pi (fun j : {j // j ≠ i} => F j.1 (z j, a)))
    (prior : ∀ i, ProbabilityMeasure (Θ i))
    (hboundedPrior : BoundedExpectedFlows K (fun i s a => v i (s i) a)
      (Measure.pi (fun i => (prior i : Measure (Θ i)))))
    (hbounded : ∀ s, BoundedExpectedFlows K (fun i s a => v i (s i) a) (Measure.dirac s)) :
    let w := fun s a => VCG.welfare (fun i => v i (s i)) a
    let wWithout := fun i (z : OthersState Θ i) a => VCG.welfare (fun j => v j.1 (z j)) a
    let W := optimalWelfare K δ w
    let WWithout := fun i => optimalWelfare (N i) δ (wWithout i)
    Measurable W ∧ (∀ i, Measurable (WWithout i)) ∧
    (∀ s a, Integrable W (K (s, a))) ∧
    (∀ i z a, Integrable (WWithout i) (N i (z, a))) ∧
    ∃ (α : State Θ → A) (hα : Measurable α)
      (αWithout : ∀ i, OthersState Θ i → A) (hαWithout : ∀ i, Measurable (αWithout i)),
    let p := pivotPayment v N δ α αWithout WWithout
    let u := fun i s r a => v i (s i) a - p r i
    let out := fun i s => αWithout i (restrictState i s)
    let outFlow := fun i s (_ : State Θ) a => v i (s i) a
    (∀ s, W s = qWelfare K δ w W s (α s) ∧
      ∀ a, qWelfare K δ w W s a ≤ W s) ∧
    (∀ i z, WWithout i z = qWelfare (N i) δ (wWithout i) (WWithout i) z (αWithout i z) ∧
      ∀ a, qWelfare (N i) δ (wWithout i) (WWithout i) z a ≤ WWithout i z) ∧
    (∀ s, discountedUtility K δ (stationaryPolicy α hα) (fun s _ a => w s a)
      0 Fin.elim0 s = W s) ∧
    (∀ i z, discountedUtility (N i) δ (stationaryPolicy (αWithout i) (hαWithout i))
      (fun z _ a => wWithout i z a) 0 Fin.elim0 z = WWithout i z) ∧
    (∀ s i, 0 ≤ p s i) ∧
    (∀ i t h s (σ : ReportingStrategy (A := A) Θ i),
      (∀ n, Integrable (fun x : State Θ × State Θ × A => u i x.1 x.2.1 x.2.2)
        (periodLaw K (reportingPolicy α hα i σ) n t (h, s))) ∧
      Summable (fun n => δ ^ n * expectedFlow K (reportingPolicy α hα i σ)
        (fun s r a => |u i s r a|) n t h s)) ∧
    (∀ i t h s, discountedUtility K δ (reportingPolicy α hα i (truthful i)) (u i) t h s =
      W s - WWithout i (restrictState i s)) ∧
    (∀ i t h s (σ : ReportingStrategy (A := A) Θ i),
      discountedUtility K δ (reportingPolicy α hα i σ) (u i) t h s ≤
        discountedUtility K δ (reportingPolicy α hα i (truthful i)) (u i) t h s) ∧
    (∀ i t h s, discountedUtility K δ
      (stationaryPolicy (out i) ((hαWithout i).comp (by
        apply Measurable.of_eval
        intro j
        exact measurable_pi_apply j.1))) (outFlow i) t h s ≤
      discountedUtility K δ (reportingPolicy α hα i (truthful i)) (u i) t h s) :=
  dynamicPivot_periodicExPost_pointwise δ hδ0 hδ1 v hv F K hK N hN hbounded

end MathlibExt.GameTheory.DynamicPivotWanted
