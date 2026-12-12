/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.InvariantGraphExponent
public import Mathlib.Topology.Order.LeftRightLim

/-!
# Left continuity at a collision of extremal invariant graphs

Take a countable sequence approaching the critical parameter. Invariance passes to its limit by
continuity of the fibre maps, with just countably many exceptional sets for each fixed time.
The extremal property identifies this invariant limit; no sign or continuity of an exponent
enters this step.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace SkewProduct

/-- A measurable section (up to null sets) takes values a.e. in the fibre sets `I θ` and is
 invariant if, for each time `t`, `f t θ (φ θ) = φ (T t θ)` almost everywhere. Null sets can
 depend on time. There are no continuity or uniform-separation requirements.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing on fold bifurcations and
 early-warning signals in population dynamics*, §2.1, (16), arXiv:1904.06507v2. -/
def IsInvariantGraphIn {Ω τ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : τ → Ω → Ω)
    (f : τ → Ω → ℝ → ℝ) (I : Ω → Set ℝ) (φ : Ω → ℝ) : Prop :=
  AEMeasurable φ μ ∧ (∀ᵐ θ ∂μ, φ θ ∈ I θ) ∧ ∀ t, ∀ᵐ θ ∂μ, f t θ (φ θ) = φ (T t θ)

private theorem graph_limit_mem {Ω τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : τ → Ω → Ω} {f : ℝ → τ → Ω → ℝ → ℝ} {I : Ω → Set ℝ} {φ : ℝ → Ω → ℝ}
    {ψ : Ω → ℝ} {c : ℝ} (hT : ∀ t, MeasurePreserving (T t) μ μ)
    (hI : ∀ᵐ θ ∂μ, IsClosed (I θ))
    (hg : ∀ᶠ b in 𝓝[<] c, IsInvariantGraphIn μ T (f b) I (φ b))
    (hc : ∀ t, ∀ᵐ θ ∂μ, ∀ x ∈ I θ, ContinuousAt (fun p : ℝ × ℝ ↦ f p.1 t θ p.2) (c, x))
    (hlim : ∀ᵐ θ ∂μ, Tendsto (fun b ↦ φ b θ) (𝓝[<] c) (𝓝 (ψ θ))) :
    IsInvariantGraphIn μ T (f c) I ψ := by
  obtain ⟨s, hs⟩ := (𝓝[<] c).exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.eventually hg)
  let v (n : ℕ) := s (n + N)
  have hv : Tendsto v atTop (𝓝[<] c) := hs.comp (tendsto_add_atTop_nat N)
  have hg' (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have hlim' := hlim.mono fun _ h ↦ h.comp hv
  have hmem : ∀ᵐ θ ∂μ, ψ θ ∈ I θ := by
    filter_upwards [hI, hlim', ae_all_iff.mpr (fun n ↦ (hg' n).2.1)] with θ hIθ hθ hval
    exact hIθ.mem_of_tendsto hθ (Eventually.of_forall hval)
  refine ⟨aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hg' n).1) hlim', hmem, ?_⟩
  intro t
  filter_upwards [hlim', (hT t).quasiMeasurePreserving.ae hlim', hc t, hmem,
    ae_all_iff.mpr (fun n ↦ (hg' n).2.2 t)] with θ hθ hTθ hcθ hmemθ heq
  have hp : Tendsto (fun n ↦ (v n, φ (v n) θ)) atTop (𝓝 (c, ψ θ)) :=
    (hv.mono_right nhdsWithin_le_nhds).prodMk_nhds hθ
  exact tendsto_nhds_unique ((hcθ _ hmemθ).tendsto.comp hp) (hTθ.congr (fun n ↦ (heq n).symm))

/-- The lower and upper extremal branches tend a.e. to their critical sections from the left.
Assume each base time map preserves `μ`.
Assume the fibre sets are closed a.e.
Assume both branches are invariant in the strip for parameters sufficiently close below `c`.
Assume joint parameter/state continuity at each critical strip point a.e. for each time map.
Assume the lower sections are nondecreasing and the upper nonincreasing in parameter a.e.,
including the critical values (use monotone extensions outside the interval of interest).
Assume every invariant critical graph in the strip lies a.e. between the critical sections.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing on fold bifurcations and
 early-warning signals in population dynamics*, proof of Theorem 4.1, arXiv:1904.06507v2. -/
theorem tendsto_extremal_graphs {Ω τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : τ → Ω → Ω} {f : ℝ → τ → Ω → ℝ → ℝ} {I : Ω → Set ℝ} {lo hi : ℝ → Ω → ℝ}
    {c : ℝ} (hT : ∀ t, MeasurePreserving (T t) μ μ) (hI : ∀ᵐ θ ∂μ, IsClosed (I θ))
    (hg : ∀ᶠ b in 𝓝[<] c, IsInvariantGraphIn μ T (f b) I (lo b) ∧
      IsInvariantGraphIn μ T (f b) I (hi b))
    (hc : ∀ t, ∀ᵐ θ ∂μ, ∀ x ∈ I θ, ContinuousAt (fun p : ℝ × ℝ ↦ f p.1 t θ p.2) (c, x))
    (hm : ∀ᵐ θ ∂μ, Monotone (fun b ↦ lo b θ) ∧ Antitone (fun b ↦ hi b θ))
    (hext : ∀ ψ, IsInvariantGraphIn μ T (f c) I ψ →
      ∀ᵐ θ ∂μ, lo c θ ≤ ψ θ ∧ ψ θ ≤ hi c θ) :
    ∀ᵐ θ ∂μ, Tendsto (fun b ↦ lo b θ) (𝓝[<] c) (𝓝 (lo c θ)) ∧
      Tendsto (fun b ↦ hi b θ) (𝓝[<] c) (𝓝 (hi c θ)) := by
  have hl := hm.mono fun θ h ↦ h.1.tendsto_leftLim c
  have hu := hm.mono fun θ h ↦ h.2.tendsto_leftLim c
  have hgl := graph_limit_mem hT hI (hg.mono fun _ h ↦ h.1) hc hl
  have hgu := graph_limit_mem hT hI (hg.mono fun _ h ↦ h.2) hc hu
  filter_upwards [hm, hext _ hgl, hext _ hgu, hl, hu] with θ h he₁ he₂ h₁ h₂
  have el := le_antisymm (h.1.leftLim_le (le_refl c)) he₁.1
  have eu := le_antisymm he₂.2 (h.2.le_leftLim (le_refl c))
  exact ⟨el ▸ h₁, eu ▸ h₂⟩
end SkewProduct
