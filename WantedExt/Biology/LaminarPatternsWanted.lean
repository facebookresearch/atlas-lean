/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquitable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Laminar patterns under cell-type-weighted lateral inhibition -/

@[expose] public section

namespace WantedExt.Biology.LaminarPatternsWanted

open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

/-- The contact weight between cells `i` and `j` of the two-type graph `G`: `w₁` if they are
adjacent and of the same type, `w₂` if they are adjacent and of different types, and `0` if they
are not adjacent. `true` labels luminal cells and `false` labels basal cells (Moore, Dale and
Woolley, equation (2.4)). -/
def contactWeight {A : Type*} (G : SimpleGraph (A × Bool)) [DecidableRel G.Adj]
    (w₁ w₂ : ℝ) (i j : A × Bool) : ℝ :=
  if G.Adj i j then if i.2 = j.2 then w₁ else w₂ else 0

/-- Input from neighboring outputs, normalized by the common total contact weight. -/
noncomputable def weightedInput {A X : Type*} [Fintype A] (G : SimpleGraph (A × Bool))
    [DecidableRel G.Adj] (n₁ n₂ : ℕ) (w₁ w₂ : ℝ) (h : X → ℝ)
    (x : A × Bool → X) (i : A × Bool) : ℝ :=
  (∑ j, contactWeight G w₁ w₂ i j * h (x j)) / (n₁ * w₁ + n₂ * w₂)

/-- A configuration with one common state in each layer. -/
def laminarState {A X : Type*} (xL xB : X) (i : A × Bool) : X :=
  if i.2 then xL else xB

/-- A periodic bilayer of SISO lateral-inhibition cells admits a heterogeneous laminar
steady state when the other-type contacts dominate and the displayed weight bound holds.
The bound allows a positive same-type contact weight only if `|T'(u*)| > 1`.

Sites form a finite abelian group, so translations wrap around the periodic geometry;
vertices are sites paired with luminal (`true`) or basal (`false`) type. This includes
finite rectangular periodic lattices in two and three dimensions. The graph records
all contacts, including those across periodic boundaries. Its layer coloring is equitable,
and `G.map Prod.snd` is the reduced graph with diagonal loops omitted; same-type weights
remain in `contactWeight` and in the normalization, rather than being discarded.

The characteristic is continuously differentiable on nonnegative inputs, and `S(u)`
is a constant-input equilibrium with output `T(u)`. Positive `n₁` and `n₂` make the
ratio `Rτ = n₁ / n₂` and the displayed division by `Rτ` well defined. The statement is for
`T = h ∘ S` positive, bounded and decreasing on the nonnegative inputs, `f` and `h` continuously
differentiable, `n₁` and `n₂` the same-type and other-type neighbour counts of every cell, and
`u*` the fixed point `u* = T(u*)` with `u* ≥ 0`.

Sources: J. W. Moore, T. C. Dale, T. E. Woolley, "Algebraic framework for determining
laminar pattern bifurcations by lateral-inhibition in 2D and 3D bilayer geometries",
arXiv:2104.12142 (2021), sections "Theory" and "Theoretical results",
https://doi.org/10.48550/arXiv.2104.12142; published as "Polarity-driven laminar pattern
formation by lateral-inhibition in 2D and 3D bilayer geometries", IMA Journal of Applied
Mathematics (2022), https://doi.org/10.1093/imamat/hxac011. -/
public theorem_wanted exists_laminar_steadyState
    (A : Type*) [Fintype A] [AddCommGroup A]
    (G : SimpleGraph (A × Bool)) [DecidableRel G.Adj]
    (hconnected : G.Connected)
    (hperiodic : ∀ (a : A) (i j : A × Bool),
      G.Adj (a + i.1, i.2) (a + j.1, j.2) ↔ G.Adj i j)
    (heven : Even (Fintype.card (A × Bool)))
    (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hneighbors : ∀ i : A × Bool,
      ((G.neighborFinset i).filter (fun j => j.2 = i.2)).card = n₁ ∧
      ((G.neighborFinset i).filter (fun j => j.2 ≠ i.2)).card = n₂)
    (hequitable : IsEquitableColoring G Prod.snd)
    (hbipartite : (G.map Prod.snd).IsBipartite)
    (d : ℕ) (f : (Fin d → ℝ) × ℝ → (Fin d → ℝ)) (h : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (S : ℝ → (Fin d → ℝ)) (T : ℝ → ℝ)
    (hS : ∀ u ∈ Set.Ici (0 : ℝ), f (S u, u) = 0)
    (hT : ∀ u ∈ Set.Ici (0 : ℝ), T u = h (S u))
    (hregular : ContDiffOn ℝ 1 T (Set.Ici 0))
    (hpositive : ∀ u ∈ Set.Ici (0 : ℝ), 0 < T u)
    (hbounded : BddAbove (T '' Set.Ici 0))
    (hdecreasing : AntitoneOn T (Set.Ici 0))
    (uStar : ℝ) (huStar : 0 ≤ uStar) (hfixed : uStar = T uStar) :
    ((n₁ * w₁ < n₂ * w₂ ∧
      w₁ < ((|deriv T uStar| - 1) / (|deriv T uStar| + 1)) *
        (w₂ / ((n₁ : ℝ) / (n₂ : ℝ)))) →
      ∃ uL uB : ℝ, 0 < uL ∧ 0 < uB ∧ uL ≠ uB ∧ S uL ≠ S uB ∧
        ∀ i : A × Bool,
          weightedInput G n₁ n₂ w₁ w₂ h (laminarState (S uL) (S uB)) i =
            (if i.2 then uL else uB) ∧
          f (laminarState (S uL) (S uB) i,
            weightedInput G n₁ n₂ w₁ w₂ h (laminarState (S uL) (S uB)) i) = 0) ∧
    ((∃ w : ℝ, 0 < w ∧
      w < ((|deriv T uStar| - 1) / (|deriv T uStar| + 1)) *
        (w₂ / ((n₁ : ℝ) / (n₂ : ℝ)))) → 1 < |deriv T uStar|)

end WantedExt.Biology.LaminarPatternsWanted
