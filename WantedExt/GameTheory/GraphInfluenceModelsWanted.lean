/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.GraphInfluenceModels

/-! # General threshold, linear threshold and cascade models of influence -/

namespace MetaMathlibExt

open MathlibExt.GameTheory.GraphInfluenceModels MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

/-- **General threshold, linear threshold and cascade models of influence.** On a finite
directed graph, general threshold scores are monotone, vanish on the empty set and lie in
`[0,1]`. Independent uniform vertex thresholds activate vertices when their scores on active
in-neighbours meet the thresholds; activation is irreversible. Linear threshold scores sum
nonnegative incoming weights, whose total at each vertex is at most one.

A cascade attempts each eligible directed edge once, recording failed attempts as well as
successful ones. Its conditional success probability depends on the previously tried
in-neighbours of the inactive target. Order independence means that permuting distinct
incoming attempts leaves the all-failure probability unchanged. Independent cascades use
fixed edge probabilities and satisfy this condition. Influence is the expected terminal
active count, including seeds, under independent uniform coordinates.

The score API extends functions to all finite subsets, but updates only pass in-neighbours.
The cascade order is a deterministic choice from eligible trials, independent of samples.
The strict cascade comparison realizes the specified probability under the continuous
uniform law, including probability zero. Finite inflationary dynamics stabilize after at
most `card V` threshold rounds or `card (V × V)` cascade trials. Expectations use the
nonnegative integral with values in `ℝ≥0∞`.

Sources: David Kempe, Jon Kleinberg and Éva Tardos, *Maximizing the Spread of Influence
through a Social Network*, KDD 2003; *Influential Nodes in a Diffusion Model for Social
Networks*, ICALP 2005. Jon Kleinberg, *Cascading Behavior in Networks: Algorithmic and
Economic Issues*, in *Algorithmic Game Theory*, Cambridge University Press, 2007. -/
public theorem_wanted graphInfluenceModels_specification
    (V : Type*) [Fintype V] [DecidableEq V] (G : Digraph V)
    (M : GeneralThresholdModel V) (L : LinearThresholdModel G)
    (C : CascadeModel V) (order : TrialOrder V)
    (p : V → V → ℝ) (hp : ∀ u v, p u v ∈ Set.Icc 0 1) :
    (∀ u v, u ∈ incoming G v ↔ G.Adj u v) ∧
    (∀ v, Monotone (M.score v)) ∧
    (∀ v, M.score v ∅ = 0) ∧
    (∀ v A, M.score v A ∈ Set.Icc 0 1) ∧
    (uniformCoordinates V =
      Measure.pi (fun _ : V => volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
    (uniformCoordinates V Set.univ = 1) ∧
    (∀ (θ : V → ℝ) (A : Finset V) v,
      v ∈ thresholdRound G M θ A ↔
        v ∈ A ∨ θ v ≤ M.score v (A ∩ incoming G v)) ∧
    (∀ (S : Finset V) (θ : V → ℝ),
      thresholdFinal G M S θ = (thresholdRound G M θ)^[Fintype.card V] S) ∧
    (∀ (S : Finset V) (θ : V → ℝ),
      thresholdRound G M θ (thresholdFinal G M S θ) = thresholdFinal G M S θ) ∧
    (∀ u v, 0 ≤ L.weight u v) ∧
    (∀ v, ∑ u ∈ incoming G v, L.weight u v ≤ 1) ∧
    (∀ v (A : Finset V),
      L.toGeneral.score v A = ∑ u ∈ A ∩ incoming G v, L.weight u v) ∧
    (∀ u v A, C.chance u v A ∈ Set.Icc 0 1) ∧
    (∀ v (past : Finset V), C.failureProbability v [] past = 1) ∧
    (∀ u v (us : List V) (past : Finset V),
      C.failureProbability v (u :: us) past =
        (1 - C.chance u v past) * C.failureProbability v us (insert u past)) ∧
    (C.IsOrderIndependent G ↔
      ∀ v (us ws : List V), us.Nodup → (∀ u ∈ us, G.Adj u v) → us.Perm ws →
        C.failureProbability v us ∅ = C.failureProbability v ws ∅) ∧
    (∀ u v A, (independentCascade p hp).chance u v A = p u v) ∧
    (independentCascade p hp).IsOrderIndependent G ∧
    (∀ (s : CascadeState V) (e : V × V),
      e ∈ availableTrials G s ↔
        G.Adj e.1 e.2 ∧ e.1 ∈ s.active ∧ e.2 ∉ s.active ∧ e ∉ s.tried) ∧
    (∀ (sample : V × V → ℝ) (s : CascadeState V),
      cascadeStep G C order sample s =
        if h : (availableTrials G s).Nonempty then
          let e := order.choose (availableTrials G s) h
          let past := Finset.univ.filter (fun u => (u, e.2) ∈ s.tried)
          ⟨if sample e < C.chance e.1 e.2 past then insert e.2 s.active else s.active,
            insert e s.tried⟩
        else s) ∧
    (∀ (S : Finset V) (sample : V × V → ℝ),
      cascadeFinal G C order S sample =
        (cascadeStep G C order sample)^[Fintype.card (V × V)] ⟨S, ∅⟩) ∧
    (∀ (S : Finset V) (sample : V × V → ℝ),
      ¬ (availableTrials G (cascadeFinal G C order S sample)).Nonempty) ∧
    (uniformCoordinates (V × V) =
      Measure.pi (fun _ : V × V => volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
    (uniformCoordinates (V × V) Set.univ = 1) ∧
    (∀ S : Finset V, thresholdInfluence G M S =
      ∫⁻ θ, (thresholdFinal G M S θ).card ∂(uniformCoordinates V)) ∧
    (∀ S : Finset V, cascadeInfluence G C order S =
      ∫⁻ sample, (cascadeFinal G C order S sample).active.card
        ∂(uniformCoordinates (V × V)))

end

end MetaMathlibExt
