/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StationaryPath
public import MathlibExt.Probability.BlumenthalZeroOne
import all MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StationaryPath
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # The deterministic-time Markov property on the canonical path space -/

public section

open MeasureTheory Set Finset Matrix
open scoped NNReal ENNReal
open MathlibExt.Probability.BlumenthalZeroOne (naturalFiltration measurable_naturalFiltration)

namespace ProbabilityTheory

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {Q : Matrix S S ℝ}

private abbrev Paths (S : Type*) := ℝ≥0 → S

-- Record observations at absolute times, with the path clock starting at c.
private def history (U : Finset ℝ≥0) (a : Paths S) (c : ℝ≥0) : Set (Paths S) :=
  {x | ∀ u ∈ U, x (u - c) = a u}

omit [DecidableEq S] [Fintype S] in
private lemma history_meas [Countable S] (U : Finset ℝ≥0) (a : Paths S) (c : ℝ≥0) :
    MeasurableSet (history U a c) := by
  simp only [history, Set.ofPred_forall]
  exact U.measurableSet_biInter fun u _ ↦
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const

private noncomputable abbrev prob (hQ : IsRateMatrix Q) (i : S) (D : Set (Paths S)) :=
  (ctmcInputMeasure hQ).real (ctmcPath Q i ⁻¹' D)

-- Peel the earliest observation. B describes everything observed after that time.
private lemma peel (hQ : IsRateMatrix Q) (i : S) {B : Set (Paths S)} (hB : MeasurableSet B)
    (v : ℝ≥0) (k : S) :
    prob hQ i {x | x v = k ∧ (fun u ↦ x (v + u)) ∈ B} =
      ctmcTransition Q v i k * prob hQ k B :=
  hQ.ctmcInputMeasure_real_ctmcPath_add i k v hB

private def endpoint (U : Finset ℝ≥0) (a : Paths S) (c s : ℝ≥0) (k : S) : Set (Paths S) :=
  history U a c ∩ {x | x (s - c) = k}

omit [DecidableEq S] [Fintype S] in
private lemma endpoint_meas [Countable S] (U : Finset ℝ≥0) (a : Paths S) (c s : ℝ≥0) (k : S) :
    MeasurableSet (endpoint U a c s k) :=
  (history_meas U a c).inter (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)

private lemma last_transition (hQ : IsRateMatrix Q) (U : Finset ℝ≥0) (a : Paths S)
    (c s t : ℝ≥0) (hcs : c ≤ s) (hst : s ≤ t) (hU : ∀ u ∈ U, c ≤ u ∧ u ≤ s) (i k j : S) :
    prob hQ i (endpoint U a c s k ∩ {x | x (t - c) = j}) =
      prob hQ i (endpoint U a c s k) * ctmcTransition Q (t - s : ℝ≥0) k j := by
  induction U using Finset.induction_on_min generalizing c i with
  | empty =>
    have he : endpoint ∅ a c s k = {x | x (s - c) = k} := by ext; simp [endpoint, history]
    rw [he]
    have eqtime : s - c + (t - s) = t - c := by rw [add_comm, tsub_add_tsub_cancel hst hcs]
    have h := peel hQ i (B := {x | x (t - s) = j})
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const) (s - c) k
    simp only [mem_ofPred_eq, eqtime] at h
    exact h.trans (congrArg₂ (· * ·) (hQ.ctmcInputMeasure_real_ctmcPath_eq i k (s - c)).symm
      (hQ.ctmcInputMeasure_real_ctmcPath_eq k j (t - s)))
  | insert v U hv ih =>
    obtain ⟨hcv, hvs⟩ := hU v (mem_insert_self ..)
    have hU' (u) (hu : u ∈ U) : v ≤ u ∧ u ≤ s :=
      ⟨(hv u hu).le, (hU u (mem_insert_of_mem hu)).2⟩
    have time (u : ℝ≥0) (hu : v ≤ u) : v - c + (u - v) = u - c := by
      rw [add_comm, tsub_add_tsub_cancel hu hcv]
    have was (x : Paths S) : x ∈ endpoint (insert v U) a c s k ↔
        x (v - c) = a v ∧ (fun u ↦ x (v - c + u)) ∈ endpoint U a v s k := by
      simp only [endpoint, history, mem_inter_iff, mem_ofPred_eq, Finset.forall_mem_insert,
        time s hvs]
      constructor
      · rintro ⟨⟨hx, hu⟩, hs⟩
        exact ⟨hx, fun u h ↦ by rw [time u (hv u h).le]; exact hu u h, hs⟩
      · rintro ⟨hx, hu, hs⟩
        exact ⟨⟨hx, fun u h ↦ by simpa only [time u (hv u h).le] using hu u h⟩, hs⟩
    have e1 : endpoint (insert v U) a c s k =
        {x | x (v - c) = a v ∧ (fun u ↦ x (v - c + u)) ∈ endpoint U a v s k} := Set.ext was
    have e2 : endpoint (insert v U) a c s k ∩ {x | x (t - c) = j} =
        {x | x (v - c) = a v ∧ (fun u ↦ x (v - c + u)) ∈
          endpoint U a v s k ∩ {y | y (t - v) = j}} := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, was, time t (hvs.trans hst), and_assoc]
    rw [e2, peel hQ i ((endpoint_meas U a v s k).inter
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)), e1,
      peel hQ i (endpoint_meas U a v s k), ih v hvs hU' (a v), mul_assoc]

-- On a finite state space, integrating a state function amounts to summing over its fibers.
private lemma integral_fibers {Ω T : Type*} [MeasurableSpace Ω] [Fintype T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] {M : Measure Ω} [IsFiniteMeasure M]
    {X : Ω → T} (hm : Measurable X) (f : T → ℝ) (A : Set Ω) :
    (∫ x in A, f (X x) ∂M) = ∑ j, M.real (X ⁻¹' {j} ∩ A) * f j := by
  rw [← integral_map hm.aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply sum_congr rfl; intro j _
  rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton _),
    Measure.restrict_apply (hm (measurableSet_singleton _))]; rfl

private lemma history_integrals (hQ : IsRateMatrix Q) {μ : S → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    [IsFiniteMeasure (ctmcPathMeasure hQ μ)] {s t : ℝ≥0} (hst : s ≤ t) (f : S → ℝ)
    (U : Finset ℝ≥0) (hu : ∀ u ∈ U, u ≤ s) (a : Paths S) :
    let M := ctmcPathMeasure hQ μ
    let p := ctmcTransition Q (t - s : ℝ≥0)
    (∫ x in history U a 0, f (x t) ∂M) = ∫ x in history U a 0, (p *ᵥ f) (x s) ∂M := by
  intro M p
  let X (x : Paths S) := (x s, x t)
  have hmX : Measurable X := (measurable_pi_apply s).prodMk (measurable_pi_apply t)
  have h2 (k j : S) : M.real (X ⁻¹' {(k, j)} ∩ history U a 0) =
      M.real ((fun x : Paths S ↦ x s) ⁻¹' {k} ∩ history U a 0) * p k j := by
    have hleft : X ⁻¹' {(k, j)} ∩ history U a 0 = endpoint U a 0 s k ∩ {x | x (t - 0) = j} := by
      ext x; simp [endpoint, X]; tauto
    have hright : (fun x : Paths S ↦ x s) ⁻¹' {k} ∩ history U a 0 = endpoint U a 0 s k := by
      ext x; simp [endpoint, and_comm]
    rw [hleft, hright, pathMeasure_real_apply hQ hμ ((endpoint_meas ..).inter
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)),
      pathMeasure_real_apply hQ hμ (endpoint_meas ..), sum_mul]
    exact sum_congr rfl fun i _ ↦ by
      rw [mul_assoc]
      exact congrArg (μ i * ·) (last_transition hQ U a 0 s t zero_le hst
        (fun u h ↦ ⟨zero_le, hu u h⟩) i k j)
  rw [integral_fibers (M := M) hmX (fun z ↦ f z.2) (history U a 0),
    integral_fibers (M := M) (X := fun x : Paths S ↦ x s) (measurable_pi_apply s) (p *ᵥ f),
    Fintype.sum_prod_type]
  exact sum_congr rfl fun k _ ↦ by simp only [h2, Matrix.mulVec, dotProduct, mul_sum, mul_assoc]

private def pastAtoms (s : ℝ≥0) : Set (Set (Paths S)) :=
  {A | ∃ (U : Finset ℝ≥0) (a : Paths S), (∀ u ∈ U, u ≤ s) ∧ A = history U a 0}

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma atoms_inter (s : ℝ≥0) : IsPiSystem (pastAtoms (S := S) s) := by
  rintro _ ⟨U, a, hu, rfl⟩ _ ⟨V, b, hv, rfl⟩ ⟨x, hx, hx'⟩
  refine ⟨U ∪ V, x, fun u h ↦ (mem_union.mp h).elim (hu u) (hv u), ?_⟩
  change (∀ u ∈ U, x (u - 0) = a u) at hx
  change (∀ u ∈ V, x (u - 0) = b u) at hx'
  ext y; simp only [history, mem_inter_iff, mem_ofPred_eq, tsub_zero, Finset.forall_mem_union]
  simp only [tsub_zero] at hx hx'
  exact and_congr (forall_congr' fun u ↦ forall_congr' fun h ↦ by rw [hx u h])
    (forall_congr' fun u ↦ forall_congr' fun h ↦ by rw [hx' u h])

omit [DecidableEq S] [Fintype S] in
private lemma atoms_generate [Countable S] (s : ℝ≥0) :
    naturalFiltration (fun t (x : Paths S) ↦ x t) measurable_pi_apply s =
      MeasurableSpace.generateFrom (pastAtoms s) := by
  apply le_antisymm
  · apply iSup₂_le; intro u hu
    apply measurable_iff_comap_le.mp
    apply @measurable_to_countable' _ _ _ _ (MeasurableSpace.generateFrom (pastAtoms s)) _
    intro j
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{u}, fun _ ↦ j, ?_, ?_⟩
    · simpa using hu
    · ext x; simp [history]
  · apply MeasurableSpace.generateFrom_le; rintro _ ⟨U, a, hU, rfl⟩
    simp only [history, tsub_zero, Set.ofPred_forall]
    exact U.measurableSet_biInter fun u h ↦ measurableSet_eq_fun
      (measurable_naturalFiltration (B := fun t (x : Paths S) ↦ x t) measurable_pi_apply (hU u h))
      measurable_const

/-- **Conditional expectation from the whole past of a finite continuous-time chain.** Let $Q$
be a rate matrix on a finite nonempty state space $S$, and let $X$ be its canonical path with
any initial distribution. Write $P_u=e^{uQ}$, acting on real state functions $f$ by
$(P_u f)(i)=\sum_{j\in S}P_u(i,j)f(j)$. For $0\le s\le t$, with
$\mathcal F_s=\sigma(X_v:0\le v\le s)$, we have
$E[f(X_t)\mid\mathcal F_s]=(P_{t-s}f)(X_s)$ almost surely.

Sources:
- T. J. Sargent and J. Stachurski, *Continuous Time Markov Chains*,
  [Chapter 3, equation (3.8)](https://continuous-time-mcs.quantecon.org/markov_prop.html#equation-markovprop),
  for the conditional probability of each state given the entire history. The state-function
  form here is for an arbitrary real function rather than a single state.
- R. Durrett, *Essentials of Stochastic Processes*, second-edition manuscript,
  [§4.1, p. 119, and §4.2, (4.7)–(4.8), pp. 124–125](https://services.math.duke.edu/~rtd/EOSP/EOSP2E.pdf#page=123),
  for the finite-history Markov property and the transition matrix exponential. -/
theorem IsRateMatrix.condExp_ctmcPathMeasure [Nonempty S] (hQ : IsRateMatrix Q) (μ : PMF S)
    (f : S → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    let M := ctmcPathMeasure hQ (fun i ↦ (μ i).toReal)
    let ℱ := naturalFiltration (fun u (x : ℝ≥0 → S) ↦ x u) measurable_pi_apply
    M[fun x ↦ f (x t) | ℱ s] =ᵐ[M] fun x ↦ (ctmcTransition Q (t - s : ℝ≥0) *ᵥ f) (x s) := by
  classical
  intro M ℱ
  let g := ctmcTransition Q (t - s : ℝ≥0) *ᵥ f
  have : IsProbabilityMeasure M := pathMeasure_probability hQ (fun i ↦ (μ i).toReal_nonneg) (by
    rw [← ENNReal.toReal_sum (fun i _ ↦ μ.apply_ne_top i)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal μ.tsum_coe)
  have hint (v : ℝ≥0) (b : S → ℝ) : Integrable (fun x : Paths S ↦ b (x v)) M :=
    (integrable_map_measure (Measurable.of_discrete (f := b)).aestronglyMeasurable
      (measurable_pi_apply v).aemeasurable).mp Integrable.of_finite
  have hgen := atoms_generate (S := S) s
  let E (A : Set (Paths S)) := (∫ x in A, f (x t) ∂M) = ∫ x in A, g (x s) ∂M
  have hbase (A) (h : A ∈ pastAtoms s) : E A := by
    obtain ⟨U, a, hu, rfl⟩ := h
    exact history_integrals hQ (fun i ↦ (μ i).toReal_nonneg) hst f U hu a
  have hfull : E univ := by
    apply hbase; refine ⟨∅, fun _ ↦ Classical.ofNonempty, by simp, ?_⟩; ext x; simp [history]
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t f)
    (fun _ _ _ ↦ (hint s g).integrableOn) (fun A hA _ ↦ Eq.symm ?_) ?_
  · refine MeasurableSpace.induction_on_inter (C := fun B _ ↦ E B) hgen (atoms_inter s)
      (by simp [E]) hbase ?_ ?_ A hA
    · intro B hm hB
      have hm' := ℱ.le s B hm
      simpa only [E, setIntegral_compl hm' (hint t f), setIntegral_compl hm' (hint s g)] using
        congrArg₂ (· - ·) (by simpa only [E, setIntegral_univ] using hfull) hB
    · intro B hd hm hB
      exact (integral_iUnion (fun n ↦ ℱ.le s _ (hm n)) hd (hint t f).integrableOn).trans
        ((tsum_congr hB).trans (integral_iUnion (fun n ↦ ℱ.le s _ (hm n)) hd
          (hint s g).integrableOn).symm)
  · exact (Measurable.of_discrete (f := g) |>.comp
      (measurable_naturalFiltration (B := fun u (x : Paths S) ↦ x u) measurable_pi_apply
        (le_refl s))).aestronglyMeasurable

end ProbabilityTheory
