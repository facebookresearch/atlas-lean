/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.ZMod.Basic

/-!
# Periodic-plus-finite abelian sandpiles on ℤ³

Configurations, finite and infinite toppling sequences, the abelian property,
and the three prediction problems for periodic-plus-finite sandpiles.
-/

@[expose] public section

namespace Cslib.AbelianSandpileWanted

open scoped BigOperators

/-- Vertices of the cubic lattice `ℤ³`. -/
abbrev SandpileVertex : Type := Fin 3 → ℤ

/-- Two vertices are adjacent when their coordinatewise absolute differences sum to one. -/
def SandpileAdj (v w : SandpileVertex) : Prop :=
  ∑ i, |v i - w i| = 1

instance (v w : SandpileVertex) : Decidable (SandpileAdj v w) :=
  inferInstanceAs (Decidable (∑ i, |v i - w i| = 1))

/-- An integer-valued chip configuration. -/
abbrev SandpileConfig : Type := SandpileVertex → ℤ

/-- A vertex is unstable if it has at least six chips. -/
def IsUnstable (S : SandpileConfig) (v : SandpileVertex) : Prop := 6 ≤ S v

/-- Toppling removes six chips from `v` and adds one chip to each neighbor. -/
def topple (S : SandpileConfig) (v : SandpileVertex) : SandpileConfig :=
  fun w => S w - (if w = v then 6 else 0) + (if SandpileAdj v w then 1 else 0)

/-- The configuration after a finite list of topplings, in order. -/
def applyTopplings : SandpileConfig → List SandpileVertex → SandpileConfig
  | S, [] => S
  | S, v :: vs => applyTopplings (topple S v) vs

/-- Each toppling in a finite sequence occurs at an unstable vertex. -/
def IsLegalTopplingSeq : SandpileConfig → List SandpileVertex → Prop
  | _, [] => True
  | S, v :: vs => IsUnstable S v ∧ IsLegalTopplingSeq (topple S v) vs

/-- Every unstable vertex is toppled at that step or later. The terminal step is
included, so a finite complete sequence ends in a stable configuration. -/
def IsCompleteTopplingSeq (S : SandpileConfig) (vs : List SandpileVertex) : Prop :=
  ∀ (k : ℕ) (_ : k ≤ vs.length) (w : SandpileVertex),
    IsUnstable (applyTopplings S (vs.take k)) w → w ∈ vs.drop k

/-- The process halts if some legal complete sequence is finite. -/
def SandpileHalts (S : SandpileConfig) : Prop :=
  ∃ vs : List SandpileVertex, IsLegalTopplingSeq S vs ∧ IsCompleteTopplingSeq S vs

/-- The number of occurrences of `v` in a finite toppling sequence. -/
def countTopplings (vs : List SandpileVertex) (v : SandpileVertex) : ℕ :=
  (vs.filter (· = v)).length

/-- A finite or infinite sequence of vertices to topple. -/
inductive TopplingSequence where
  | finite (vertices : List SandpileVertex)
  | infinite (vertices : ℕ → SandpileVertex)

/-- The first `k` topplings, or the whole sequence if its length is smaller. -/
def TopplingSequence.prefix : TopplingSequence → ℕ → List SandpileVertex
  | .finite vs, k => vs.take k
  | .infinite a, k => List.ofFn (fun i : Fin k => a i)

/-- The configuration immediately before toppling number `k`. -/
def TopplingSequence.configAfter (a : TopplingSequence) (S : SandpileConfig)
    (k : ℕ) : SandpileConfig :=
  applyTopplings S (a.prefix k)

/-- Every toppling, in a finite or infinite sequence, occurs at an unstable vertex. -/
def IsLegalSequence (S : SandpileConfig) : TopplingSequence → Prop
  | .finite vs => IsLegalTopplingSeq S vs
  | .infinite a => ∀ k, IsUnstable ((TopplingSequence.infinite a).configAfter S k) (a k)

/-- Every vertex unstable at a step, including the start, is toppled at that step or later. -/
def IsCompleteSequence (S : SandpileConfig) : TopplingSequence → Prop
  | .finite vs => IsCompleteTopplingSeq S vs
  | .infinite a => ∀ (k : ℕ) (w : SandpileVertex),
      IsUnstable ((TopplingSequence.infinite a).configAfter S k) w →
        ∃ j : ℕ, k ≤ j ∧ a j = w

/-- Occurrence counts in `ℕ∞`: finite counts agree with `countTopplings`, and
infinite sequences have the supremum of their finite-prefix counts. -/
noncomputable def topplingCount : TopplingSequence → SandpileVertex → ℕ∞
  | .finite vs, v => countTopplings vs v
  | .infinite a, v => ⨆ k : ℕ, (countTopplings ((TopplingSequence.infinite a).prefix k) v : ℕ∞)

/-- The infimum of occurrence counts over legal complete toppling sequences. -/
noncomputable def sandpileOdometer (S : SandpileConfig) (v : SandpileVertex) : ℕ∞ :=
  ⨅ (a : TopplingSequence) (_ : IsLegalSequence S a) (_ : IsCompleteSequence S a),
    topplingCount a v

/-- Legal complete toppling sequences exist for every integer-valued configuration
on `ℤ³`, and every such sequence has the same occurrence counts, given by
`sandpileOdometer` (the abelian property).

Source: H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable
in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666,
2018, doi:10.1137/16M1091964; Section 1, Lemmas 1–2 in arXiv:1508.00161v2. -/
public theorem_wanted sandpile_abelian_property_wanted :
    ∀ S : SandpileConfig,
      (∃ a : TopplingSequence, IsLegalSequence S a ∧ IsCompleteSequence S a) ∧
      ∀ a : TopplingSequence, IsLegalSequence S a → IsCompleteSequence S a →
        topplingCount a = sandpileOdometer S

/-- Finite p+f data: three positive periods, integer values on the finite torus,
and a finite list of nonnegative chip additions. -/
structure PeriodicPlusFiniteSandpile where
  nx : ℕ
  ny : ℕ
  nz : ℕ
  nx_pos : 1 ≤ nx
  ny_pos : 1 ≤ ny
  nz_pos : 1 ≤ nz
  base : ZMod nx → ZMod ny → ZMod nz → ℤ
  additions : List (SandpileVertex × ℕ)

/-- The periodic base lifted to `ℤ³`, plus the finite chip additions. -/
def PeriodicPlusFiniteSandpile.toConfig (P : PeriodicPlusFiniteSandpile) :
    SandpileConfig :=
  fun v =>
    P.base (v 0) (v 1) (v 2) +
      (P.additions.filterMap (fun a => if a.1 = v then some (a.2 : ℤ) else none)).sum

/-- Does the origin topple at least once in the p+f sandpile process? -/
def VertexPrediction (P : PeriodicPlusFiniteSandpile) : Prop :=
  1 ≤ sandpileOdometer P.toConfig 0

/-- Are there infinitely many topplings in total: infinitely many vertices topple,
or some vertex topples infinitely often? -/
def GlobalHaltingPrediction (P : PeriodicPlusFiniteSandpile) : Prop :=
  { v | 1 ≤ sandpileOdometer P.toConfig v }.Infinite ∨
    ∃ v, sandpileOdometer P.toConfig v = ⊤

/-- Does the origin topple infinitely often in the p+f sandpile process? -/
def LocalHaltingPrediction (P : PeriodicPlusFiniteSandpile) : Prop :=
  sandpileOdometer P.toConfig 0 = ⊤

end Cslib.AbelianSandpileWanted
