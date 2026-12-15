/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain.Model
public import Domains.Biology.Ecology.StochasticFoodChain.Flow
public import Mathlib

/-!
# Markov layer for the stochastic food chain

Chapman–Kolmogorov identity for `transitionLaw` from an abstract measurable solution
functional `flow`.
-/

@[expose] public section

open Domains.Biology.Ecology.StochasticFoodChain


noncomputable section

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainMarkov
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BoundedContinuousFunction
open WantedExt.Biology.StochasticFoodChainWanted ProbabilityTheory.BrownianReal
open Domains.Biology.Ecology.StochasticFoodChain.FoodChainFlow (noise shiftPath IsSolution)

section Defs

variable {n : ℕ} {Ω : Type*}


lemma continuous_noise {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : ∀ l, Continuous (fun t => B l t ω)) : Continuous (noise Γ B ω) := by
  unfold noise
  exact continuous_pi fun k => continuous_finsetSum _ fun l _ => continuous_const.mul (h l)

lemma continuous_shiftPath {w : ℝ≥0 → Fin n → ℝ} (hw : Continuous w) (t₀ : ℝ≥0) :
    Continuous (shiftPath w t₀) := by
  unfold shiftPath
  exact (hw.comp (continuous_const.add continuous_id)).sub continuous_const

lemma IsSolution.mem_closedOrthant {a : Coefficients n} {Γ : Matrix (Fin n) (Fin n) ℝ}
    {w : ℝ≥0 → Fin n → ℝ} {x : State n} {y : ℝ≥0 → State n} (h : IsSolution a Γ w x y)
    (hx : x ∈ closedOrthant n) (t : ℝ≥0) : y t ∈ closedOrthant n := by
  intro k
  rcases (hx k).eq_or_lt with h0 | hpos
  · exact ((h.2.2 t k).1 h0.symm).ge
  · exact ((h.2.2 t k).2 hpos).1.le

lemma measurableSet_closedOrthant : MeasurableSet (closedOrthant n) := by
  have : closedOrthant n = ⋂ k, {x : State n | 0 ≤ x k} := by
    ext x; simp [closedOrthant]
  rw [this]
  exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (measurable_pi_apply k)

end Defs

section General

variable {Ω : Type*} [MeasurableSpace Ω]

/- If the pairs `(f i, g i)` are mutually independent over `i` and each `f i` is independent
of `g i`, then the vector `(f i)_i` is independent of the vector `(g i)_i`. -/
lemma indepFun_pi_of_iIndepFun_pair {ι : Type*} [Finite ι] {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ι → Ω → α} {g : ι → Ω → β} (hf : ∀ i, AEMeasurable (f i) μ)
    (hg : ∀ i, AEMeasurable (g i) μ)
    (hind : iIndepFun (fun i ω => (f i ω, g i ω)) μ) (hfg : ∀ i, IndepFun (f i) (g i) μ) :
    IndepFun (fun ω i => f i ω) (fun ω i => g i ω) μ := by
  have := Fintype.ofFinite ι
  have hF : iIndepFun f μ := hind.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hG : iIndepFun g μ := hind.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  rw [indepFun_iff_map_prod_eq_prod_map_map (AEMeasurable.of_eval hf) (AEMeasurable.of_eval hg),
    hF.map_fun_eq_pi_map hf, hG.map_fun_eq_pi_map hg]
  have hpair : μ.map (fun ω i => (f i ω, g i ω)) =
      Measure.pi (fun i => (μ.map (f i)).prod (μ.map (g i))) := by
    rw [hind.map_fun_eq_pi_map (fun i => (hf i).prodMk (hg i))]
    congr 1
    funext i
    exact (hfg i).map_prod_eq_prod_map_map (hf i) (hg i)
  have he : (fun ω => ((fun i => f i ω), (fun i => g i ω))) =
      (MeasurableEquiv.arrowProdEquivProdArrow α β ι) ∘ (fun ω i => (f i ω, g i ω)) := rfl
  rw [he, ← AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable
    (AEMeasurable.of_eval fun i => (hf i).prodMk (hg i)), hpair]
  exact (measurePreserving_arrowProdEquivProdArrow α β ι _ _).map_eq

/- Two pre-Brownian motions have the same law on any countable set of times. -/
lemma map_restrict_eq_of_isPreBrownianReal {Y Z : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
    (hY : IsPreBrownianReal Y μ) (hZ : IsPreBrownianReal Z μ) (C : Set ℝ≥0) [Countable C] :
    μ.map (fun ω (c : C) => Y c ω) = μ.map (fun ω (c : C) => Z c ω) := by
  have hμ : IsProbabilityMeasure μ := hY.isGaussianProcess.isProbabilityMeasure
  have key : ∀ W : ℝ≥0 → Ω → ℝ, IsPreBrownianReal W μ → ∀ J : Finset C,
      (μ.map (fun ω (c : C) => W c ω)).map J.restrict =
        (projectiveFamily (J.map (Function.Embedding.subtype _))).map
          (fun v (j : J) => v ⟨j.1.1, Finset.mem_map_of_mem _ j.2⟩) := by
    intro W hW J
    have hmeasW : AEMeasurable (fun ω (c : C) => W c ω) μ :=
      AEMeasurable.of_eval fun c => hW.aemeasurable c
    rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict J).aemeasurable hmeasW,
      ← (hW.hasLaw (J.map (Function.Embedding.subtype _))).map_eq,
      AEMeasurable.map_map_of_aemeasurable
        (Measurable.of_eval fun j => measurable_pi_apply _).aemeasurable
        (hW.hasLaw (J.map (Function.Embedding.subtype _))).aemeasurable]
    rfl
  refine IsProjectiveLimit.unique
    (P := fun J => (μ.map (fun ω (c : C) => Y c ω)).map J.restrict) (fun J => rfl) (fun J => ?_)
  dsimp only
  rw [key Z hZ J, key Y hY J]

end General

section Markov

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}

/- **Weak Markov property of a vector of independent Brownian motions, on countable sets of
times.** The past coordinates `B l d` (`d ∈ D₁ ⊆ [0, t]`) are independent of the shifted
coordinates `B l (t + d) - B l t` (`d ∈ D₂`). -/
lemma indepFun_past_shift [IsProbabilityMeasure P] (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (t : ℝ≥0) (D₁ D₂ : Set ℝ≥0)
    (hD₁ : D₁ ⊆ Set.Iic t) [Countable D₁] [Countable D₂] :
    IndepFun (fun ω (l : Fin n) (d : D₁) => B l d ω)
      (fun ω (l : Fin n) (d : D₂) => B l (t + d) ω - B l t ω) P := by
  refine indepFun_pi_of_iIndepFun_pair
    (fun l => AEMeasurable.of_eval fun d => (hB l).aemeasurable _)
    (fun l => AEMeasurable.of_eval fun d => ((hB l).aemeasurable _).sub ((hB l).aemeasurable _))
    ?_ ?_
  · exact hBindep.comp
      (fun _ (p : ℝ≥0 → ℝ) => ((fun d : D₁ => p d), (fun d : D₂ => p (t + d) - p t)))
      (fun _ => by fun_prop)
  · intro l
    have h := ((hB l).toIsPreBrownianReal.indepFun_shift t).comp
      (φ := fun (p : ℝ≥0 → ℝ) (d : D₂) => p d)
      (ψ := fun (p : Set.Iic t → ℝ) (d : D₁) => p ⟨d, hD₁ d.2⟩) (by fun_prop) (by fun_prop)
    exact h.symm

/- **The shifted vector Brownian motion has the law of the original one, on a countable set
of times.** -/
lemma map_shift_eq (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (t : ℝ≥0) (D : Set ℝ≥0)
    [Countable D] :
    P.map (fun ω (l : Fin n) (d : D) => B l (t + d) ω - B l t ω) =
      P.map (fun ω (l : Fin n) (d : D) => B l d ω) := by
  have hWi : iIndepFun (fun l ω (d : D) => B l (t + d) ω - B l t ω) P :=
    hBindep.comp (fun _ (p : ℝ≥0 → ℝ) (d : D) => p (t + d) - p t) (fun _ => by fun_prop)
  have hUi : iIndepFun (fun l ω (d : D) => B l d ω) P :=
    hBindep.comp (fun _ (p : ℝ≥0 → ℝ) (d : D) => p d) (fun _ => by fun_prop)
  have hWm : ∀ l, AEMeasurable (fun ω (d : D) => B l (t + d) ω - B l t ω) P :=
    fun l => AEMeasurable.of_eval fun d => ((hB l).aemeasurable _).sub ((hB l).aemeasurable _)
  have hUm : ∀ l, AEMeasurable (fun ω (d : D) => B l d ω) P :=
    fun l => AEMeasurable.of_eval fun d => (hB l).aemeasurable _
  rw [hWi.map_fun_eq_pi_map hWm, hUi.map_fun_eq_pi_map hUm]
  congr 1
  funext l
  exact map_restrict_eq_of_isPreBrownianReal ((hB l).shift t).toIsPreBrownianReal
    (hB l).toIsPreBrownianReal D

end Markov

section FoodChain

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : Coefficients n}
  {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → State n → Ω → State n}

lemma measurable_X (hX : IsFoodChain P a Γ B X) (t : ℝ≥0) (x : State n) :
    Measurable (X t x) :=
  hX.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

lemma ae_isSolution (hB : ∀ k, IsBrownianReal (B k) P) (hX : IsFoodChain P a Γ B X)
    {x : State n} (hx : x ∈ closedOrthant n) :
    ∀ᵐ ω ∂P, Continuous (noise Γ B ω) ∧ IsSolution a Γ (noise Γ B ω) x (fun t => X t x ω) := by
  have hc : ∀ᵐ ω ∂P, ∀ l, Continuous (fun t => B l t ω) := ae_all_iff.2 fun l => (hB l).cont
  filter_upwards [hc, hX.2.2 x hx] with ω hω h
  exact ⟨continuous_noise hω, h⟩

lemma ae_flow_eq (flow : State n → (ℝ≥0 → Fin n → ℝ) → ℝ≥0 → State n)
    (hid : ∀ w x y, Continuous w → x ∈ closedOrthant n → IsSolution a Γ w x y →
      ∀ t, flow x w t = y t)
    (hB : ∀ k, IsBrownianReal (B k) P) (hX : IsFoodChain P a Γ B X) {x : State n}
    (hx : x ∈ closedOrthant n) :
    ∀ᵐ ω ∂P, ∀ t, flow x (noise Γ B ω) t = X t x ω := by
  filter_upwards [ae_isSolution hB hX hx] with ω h
  exact hid _ _ _ h.1 hx h.2

/- The transition law from a point of the closed orthant is carried by the closed orthant. -/
theorem transitionLaw_compl_closedOrthant (hX : IsFoodChain P a Γ B X) {x : State n}
    (hx : x ∈ closedOrthant n) (t : ℝ≥0) :
    transitionLaw P X t x (closedOrthant n)ᶜ = 0 := by
  unfold transitionLaw
  rw [Measure.map_apply (measurable_X hX t x) measurableSet_closedOrthant.compl]
  have h : ∀ᵐ ω ∂P, X t x ω ∈ closedOrthant n := by
    filter_upwards [hX.2.2 x hx] with ω h
    exact (show IsSolution a Γ (noise Γ B ω) x (fun t => X t x ω) from h).mem_closedOrthant hx t
  rw [ae_iff] at h
  exact h

/- The transition law from a point of the closed orthant is the law of the flow driven by
the noise. -/
theorem transitionLaw_eq_map_flow (flow : State n → (ℝ≥0 → Fin n → ℝ) → ℝ≥0 → State n)
    (hid : ∀ w x y, Continuous w → x ∈ closedOrthant n → IsSolution a Γ w x y →
      ∀ t, flow x w t = y t)
    (hB : ∀ k, IsBrownianReal (B k) P) (hX : IsFoodChain P a Γ B X) :
    ∀ x ∈ closedOrthant n, ∀ t,
      transitionLaw P X t x = Measure.map (fun ω => flow x (noise Γ B ω) t) P := by
  intro x hx t
  refine Measure.map_congr ?_
  filter_upwards [ae_flow_eq flow hid hB hX hx] with ω h
  exact (h t).symm

/- **Chapman–Kolmogorov identity** for the transition law of the food chain. -/
theorem chapmanKolmogorov_of_flow
    (flow : State n → (ℝ≥0 → Fin n → ℝ) → ℝ≥0 → State n)
    (hmeas : ∀ t : ℝ≥0, ∃ D : Set ℝ≥0, D.Countable ∧ D ⊆ Set.Icc 0 t ∧
      ∃ G : State n × (D → (Fin n → ℝ)) → State n, Measurable G ∧
        ∀ x w, flow x w t = G (x, fun d => w d))
    (hid : ∀ w x y, Continuous w → x ∈ closedOrthant n → IsSolution a Γ w x y →
      ∀ t, flow x w t = y t)
    (hshift : ∀ w x y t₀, x ∈ closedOrthant n → IsSolution a Γ w x y →
      IsSolution a Γ (shiftPath w t₀) (y t₀) (fun u => y (t₀ + u)))
    -- the hypotheses of `persistence_extinction` on P, B, X:
    [IsProbabilityMeasure P] (hB : ∀ k, IsBrownianReal (B k) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) (hX : IsFoodChain P a Γ B X) :
    ∀ x ∈ closedOrthant n, ∀ t s : ℝ≥0, ∀ A : Set (State n), MeasurableSet A →
      transitionLaw P X (t + s) x A = ∫⁻ y, transitionLaw P X s y A ∂(transitionLaw P X t x) := by
  intro x hx t s A hA
  obtain ⟨D₁, hD₁c, hD₁t, G₁, hG₁, hflow₁⟩ := hmeas t
  obtain ⟨D₂, hD₂c, -, G₂, hG₂, hflow₂⟩ := hmeas s
  have : Countable D₁ := hD₁c.to_subtype
  have : Countable D₂ := hD₂c.to_subtype
  -- the noise mixing maps
  let Φ₁ : (Fin n → D₁ → ℝ) → (D₁ → Fin n → ℝ) := fun z d k => ∑ l, Γ l k * z l d
  let Φ₂ : (Fin n → D₂ → ℝ) → (D₂ → Fin n → ℝ) := fun z d k => ∑ l, Γ l k * z l d
  have hΦ₁ : Measurable Φ₁ := by fun_prop
  have hΦ₂ : Measurable Φ₂ := by fun_prop
  -- past, shifted and reference coordinates on countably many times
  let V : Ω → Fin n → D₁ → ℝ := fun ω l d => B l d ω
  let W : Ω → Fin n → D₂ → ℝ := fun ω l d => B l (t + d) ω - B l t ω
  let U : Ω → Fin n → D₂ → ℝ := fun ω l d => B l d ω
  have hWm : AEMeasurable W P := AEMeasurable.of_eval fun l => AEMeasurable.of_eval fun d =>
    ((hB l).aemeasurable _).sub ((hB l).aemeasurable _)
  have hUm : AEMeasurable U P := AEMeasurable.of_eval fun l => AEMeasurable.of_eval fun d =>
    (hB l).aemeasurable _
  have hVW : IndepFun V W P :=
    indepFun_past_shift hB hBindep t D₁ D₂ (fun d hd => (hD₁t hd).2)
  have hWU : P.map W = P.map U := map_shift_eq hB hBindep t D₂
  -- the state at time `t` and the shifted noise
  let Y : Ω → State n := X t x
  let N : Ω → D₂ → Fin n → ℝ := fun ω => Φ₂ (W ω)
  let N₀ : Ω → D₂ → Fin n → ℝ := fun ω => Φ₂ (U ω)
  have hYm : Measurable Y := measurable_X hX t x
  have hNm : AEMeasurable N P := hΦ₂.comp_aemeasurable hWm
  have hN₀m : AEMeasurable N₀ P := hΦ₂.comp_aemeasurable hUm
  have hlawN : P.map N = P.map N₀ := by
    rw [show N = Φ₂ ∘ W from rfl, show N₀ = Φ₂ ∘ U from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hΦ₂.aemeasurable hWm,
      ← AEMeasurable.map_map_of_aemeasurable hΦ₂.aemeasurable hUm, hWU]
  have hY' : Y =ᵐ[P] fun ω => G₁ (x, Φ₁ (V ω)) := by
    filter_upwards [ae_flow_eq flow hid hB hX hx] with ω h
    exact (h t).symm.trans (hflow₁ x _)
  have hYN : IndepFun Y N P := by
    have h := hVW.comp (φ := fun z => G₁ (x, Φ₁ z)) (ψ := Φ₂)
      (hG₁.comp (measurable_const.prodMk hΦ₁)) hΦ₂
    exact h.congr hY'.symm (ae_eq_refl _)
  have hLHS : X (t + s) x =ᵐ[P] fun ω => G₂ (Y ω, N ω) := by
    filter_upwards [ae_isSolution hB hX hx] with ω h
    obtain ⟨hc, hsol⟩ := h
    have h2 := hid _ _ _ (continuous_shiftPath hc t) (hsol.mem_closedOrthant hx t)
      (hshift _ _ _ t hx hsol) s
    have h3 : (fun d : D₂ => shiftPath (noise Γ B ω) t d) = N ω := by
      funext d k
      change noise Γ B ω (t + d) k - noise Γ B ω t k = ∑ l, Γ l k * (B l (t + d) ω - B l t ω)
      simp only [noise, mul_sub, Finset.sum_sub_distrib]
    calc X (t + s) x ω = G₂ (X t x ω, fun d : D₂ => shiftPath (noise Γ B ω) t d) :=
          h2.symm.trans (hflow₂ _ _)
      _ = G₂ (Y ω, N ω) := congrArg (fun z => G₂ (X t x ω, z)) h3
  have hS : MeasurableSet (G₂ ⁻¹' A) := hG₂ hA
  have hae : ∀ᵐ y ∂(transitionLaw P X t x), y ∈ closedOrthant n := by
    rw [ae_iff]
    exact transitionLaw_compl_closedOrthant hX hx t
  calc transitionLaw P X (t + s) x A
      = P ((fun ω => G₂ (Y ω, N ω)) ⁻¹' A) := by
        unfold transitionLaw
        rw [Measure.map_apply (measurable_X hX _ _) hA]
        refine measure_congr ?_
        filter_upwards [hLHS] with ω h
        change (X (t + s) x ω ∈ A) ↔ (G₂ (Y ω, N ω) ∈ A)
        rw [h]
    _ = (P.map fun ω => (Y ω, N ω)) (G₂ ⁻¹' A) := by
        rw [Measure.map_apply_of_aemeasurable (hYm.aemeasurable.prodMk hNm) hS]
        rfl
    _ = ((P.map Y).prod (P.map N)) (G₂ ⁻¹' A) := by
        rw [hYN.map_prod_eq_prod_map_map hYm.aemeasurable hNm]
    _ = ∫⁻ y, P.map N (Prod.mk y ⁻¹' (G₂ ⁻¹' A)) ∂(P.map Y) := Measure.prod_apply hS
    _ = ∫⁻ y, transitionLaw P X s y A ∂(transitionLaw P X t x) := by
        rw [hlawN]
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with y hy
        rw [Measure.map_apply_of_aemeasurable hN₀m (measurable_prodMk_left hS)]
        unfold transitionLaw
        rw [Measure.map_apply (measurable_X hX s y) hA]
        refine measure_congr ?_
        filter_upwards [ae_flow_eq flow hid hB hX hy] with ω h
        change (G₂ (y, N₀ ω) ∈ A) ↔ (X s y ω ∈ A)
        rw [← h s, hflow₂ y (noise Γ B ω)]
        rfl

/- **Feller continuity on the closed orthant**, from continuity of the flow in its initial
state along continuous noise paths starting at zero. -/
theorem feller_of_flow (flow : State n → (ℝ≥0 → Fin n → ℝ) → ℝ≥0 → State n)
    (hid : ∀ w x y, Continuous w → x ∈ closedOrthant n → IsSolution a Γ w x y →
      ∀ t, flow x w t = y t)
    (hcont : ∀ w, Continuous w → w 0 = 0 → ∀ t,
      ContinuousOn (fun x => flow x w t) (closedOrthant n))
    [IsProbabilityMeasure P] (hB : ∀ k, IsBrownianReal (B k) P) (hX : IsFoodChain P a Γ B X) :
    ∀ t, ∀ f : State n →ᵇ ℝ,
      ContinuousOn (fun y => ∫ z, f z ∂(transitionLaw P X t y)) (closedOrthant n) := by
  intro t f
  have hc : ∀ᵐ ω ∂P, ∀ l, Continuous (fun t => B l t ω) := ae_all_iff.2 fun l => (hB l).cont
  have h0 : ∀ᵐ ω ∂P, ∀ l, B l 0 ω = 0 :=
    ae_all_iff.2 fun l => (hB l).eval_zero_ae_eq_zero
  have hF : ContinuousOn (fun y => ∫ ω, f (flow y (noise Γ B ω) t) ∂P) (closedOrthant n) := by
    refine continuousOn_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ (integrable_const _) ?_
    · intro y hy
      have h : (fun ω => f (X t y ω)) =ᵐ[P] fun ω => f (flow y (noise Γ B ω) t) := by
        filter_upwards [ae_flow_eq flow hid hB hX hy] with ω h
        rw [h t]
      exact (f.continuous.measurable.comp (measurable_X hX t y)).aestronglyMeasurable.congr h
    · intro y _
      exact Eventually.of_forall fun ω => f.norm_coe_le_norm _
    · filter_upwards [hc, h0] with ω hω h0ω
      have hw0 : noise Γ B ω 0 = 0 := by
        funext k
        simp [noise, h0ω]
      exact f.continuous.comp_continuousOn (hcont _ (continuous_noise hω) hw0 t)
  refine hF.congr fun y hy => ?_
  change ∫ z, f z ∂(Measure.map (X t y) P) = ∫ ω, f (flow y (noise Γ B ω) t) ∂P
  rw [integral_map (measurable_X hX t y).aemeasurable f.continuous.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_flow_eq flow hid hB hX hy] with ω h
  rw [h t]

end FoodChain

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainMarkov
end
