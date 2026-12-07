/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Random.KargerMinCut
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Karger

universe u

open scoped NNReal ENNReal

/-- Nonnegative real weights, one for each edge occurrence of the multigraph. -/
structure WeightedState (V : Type u) where
  state : State V
  weights : List ℝ≥0

def WeightedState.Valid {V : Type u} [DecidableEq V] (G : WeightedState V) : Prop :=
  G.state.Valid ∧ G.weights.length = G.state.edges.length

def WeightedState.edgeWeight {V : Type u} (G : WeightedState V)
    (i : Fin G.state.edges.length) : ℝ≥0 :=
  G.weights[i.val]?.getD 0

def WeightedState.totalWeight {V : Type u} (G : WeightedState V) : ℝ≥0 :=
  ∑ i : Fin G.state.edges.length, G.edgeWeight i

def WeightedState.cutWeight {V : Type u} (G : WeightedState V) (X : V → Bool) : ℝ≥0 :=
  ((G.state.edges.zip G.weights).filter fun ew => X ew.1.1 != X ew.1.2).map Prod.snd |>.sum

/-- The underlying contraction is unchanged; surviving occurrences retain their weights. -/
def WeightedState.contract {V : Type u} [DecidableEq V] (G : WeightedState V)
    (e : V × V) : WeightedState V where
  state := Cslib.Algorithms.Lean.Karger.contract G.state e
  weights := (((G.state.edges.zip G.weights).map fun ew =>
    ((rename e.2 e.1 ew.1.1, rename e.2 e.1 ew.1.2), ew.2)).filter
      fun ew => ew.1.1 ≠ ew.1.2).map Prod.snd

noncomputable def WeightedState.edgeLaw {V : Type u} (G : WeightedState V)
    (h : G.totalWeight ≠ 0) : PMF (Fin G.state.edges.length) :=
  PMF.ofFintype (fun i => ((G.edgeWeight i / G.totalWeight : ℝ≥0) : ℝ≥0∞)) (by
    rw [← ENNReal.ofNNReal_finsetSum, ← Finset.sum_div]
    change ((G.totalWeight / G.totalWeight : ℝ≥0) : ℝ≥0∞) = 1
    simp [h])

/-- A contraction result together with the map from original to current super-vertices. -/
structure ContractionResult (V : Type u) where
  graph : WeightedState V
  lift : V → V

/-- Exactly the requested number of contractions; `none` denotes an undefined weighted draw. -/
noncomputable def contractSteps {V : Type u} [DecidableEq V] :
    ℕ → WeightedState V → PMF (Option (ContractionResult V))
  | 0, G => PMF.pure (some ⟨G, id⟩)
  | steps + 1, G =>
      if h : G.totalWeight = 0 then PMF.pure none
      else (G.edgeLaw h).bind fun i =>
        let e := G.state.edges[i]
        (contractSteps steps (G.contract e)).map fun r =>
          r.map fun H => ⟨H.graph, H.lift ∘ rename e.2 e.1⟩

noncomputable def contractTo {V : Type u} [DecidableEq V] (t : ℕ) (G : WeightedState V) :
    PMF (Option (ContractionResult V)) :=
  contractSteps (G.state.verts.length - t) G

noncomputable def fastCutTarget (n : ℕ) : ℕ :=
  ⌈1 + (n : ℝ) / Real.sqrt 2⌉₊

theorem fastCutTarget_lt (n : ℕ) (hn : 7 ≤ n) : fastCutTarget n < n := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsLower : (7 : ℝ) / 5 ≤ Real.sqrt 2 := by nlinarith
  have hnReal : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hbound : 1 + (n : ℝ) / Real.sqrt 2 ≤ (n : ℝ) - 1 := by
    apply (le_sub_iff_add_le).mpr
    have hd : (n : ℝ) / Real.sqrt 2 ≤ (n : ℝ) - 2 := by
      apply (div_le_iff₀ hs).mpr
      nlinarith
    linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have ht : fastCutTarget n ≤ n - 1 := by
    apply Nat.ceil_le.mpr
    simpa [hcast] using hbound
  omega

def terminalCut {V : Type u} [DecidableEq V] (G : WeightedState V) : V → Bool :=
  fun v => decide (G.state.verts.head? = some v)

def liftCut {V : Type u} (H : ContractionResult V) (X : V → Bool) : V → Bool :=
  X ∘ H.lift

noncomputable def smallerCut {V : Type u} (G : WeightedState V)
    (X Y : Option (V → Bool)) : Option (V → Bool) :=
  match X, Y with
  | some X, some Y => some (if G.cutWeight X ≤ G.cutWeight Y then X else Y)
  | _, _ => none

/-- The unweighted support of the positive-weight edges, using the prerequisite min-cut model. -/
noncomputable def WeightedState.positiveSupport {V : Type u} (G : WeightedState V) : State V where
  verts := G.state.verts
  edges := ((G.state.edges.zip G.weights).filter fun ew => 0 < ew.2).map Prod.fst

/--
**Karger–Stein FastCut.** Specify its cut-valued probability law on finite weighted multigraphs
with nonnegative real edge weights. For fewer than seven super-vertices, contract to two and
return the lifted terminal cut. Otherwise contract two independent copies to
`⌈1 + n / √2⌉`, recursively sample their cuts independently, lift them, and return the one with
smaller weight (choose the first on a tie). Every edge occurrence is sampled with probability
equal to its weight divided by the total edge weight.

The displayed algorithm is partial when a required contraction has zero total edge weight,
or when the input has fewer than two vertices; `none` records such undefined executions.
It returns an actual cut almost surely when the positive-weight support has positive minimum
cut size. This is a totality conclusion, not a restriction on the weighted input model.
Contraction counts are determined by the target, and `fastCutTarget_lt` ensures strict decrease
of the recursive calls on valid graphs.

Source: D. R. Karger and C. Stein, “A New Approach to the Minimum Cut Problem,”
*Journal of the ACM* 43(4), 1996.
-/
def_wanted fastCut {V : Type u} [DecidableEq V] :
    { F : WeightedState V → PMF (Option (V → Bool)) //
      (∀ G, G.Valid →
        F G =
          if G.state.verts.length < 2 then PMF.pure none
          else if G.state.verts.length < 7 then
            (contractTo 2 G).map fun r =>
              r.map fun H => liftCut H (terminalCut H.graph)
          else
            let t := fastCutTarget G.state.verts.length
            (contractTo t G).bind fun r₁ =>
              (contractTo t G).bind fun r₂ =>
                match r₁, r₂ with
                | some H₁, some H₂ =>
                    (F H₁.graph).bind fun X₁ =>
                      (F H₂.graph).map fun X₂ =>
                        smallerCut G (X₁.map (liftCut H₁)) (X₂.map (liftCut H₂))
                | _, _ => PMF.pure none) ∧
      (∀ G, G.Valid → ∀ X, some X ∈ (F G).support → IsCut G.state X) ∧
      (∀ G, G.Valid → (∃ k, IsMinCut G.positiveSupport k ∧ 0 < k) → (F G) none = 0) }

end Cslib.Algorithms.Lean.Karger
