/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-! # Stable one-to-many matchings with coalitional stability -/

@[expose] public section

namespace MathlibExt.GameTheory.StableOneToManyMatchingWanted

open MathlibExt.Order

structure OneToManyMarket (Firm Worker : Type*) [Fintype Firm] [Fintype Worker]
    [DecidableEq Worker] where
  quota : Firm → ℕ
  hquota : ∀ f, 0 < quota f
  firmUtil : Firm → Finset Worker → ℝ
  hfirmUtil_inj : ∀ f S T, firmUtil f S = firmUtil f T → S = T
  hresp_rank : ∀ f W' w w', w ∉ W' → w' ∉ W' →
    ((firmUtil f (insert w' W') > firmUtil f (insert w W')) ↔
      firmUtil f {w'} > firmUtil f {w})
  hresp_single : ∀ f W' w, w ∉ W' →
    ((firmUtil f (insert w W') > firmUtil f W') ↔
      firmUtil f {w} > firmUtil f ∅)
  wpref : Worker → StrictTotalOrder (Option Firm)

structure OneToManyMatching {Firm Worker : Type*} [Fintype Firm] [Fintype Worker]
    [DecidableEq Worker] (M : OneToManyMarket Firm Worker) where
  assign : Worker → Option Firm
  hired : Firm → Finset Worker
  quota_ok : ∀ f, (hired f).card ≤ M.quota f
  consistent : ∀ f w, w ∈ hired f ↔ assign w = some f

def firmPayoff {Firm Worker : Type*} [Fintype Firm] [Fintype Worker] [DecidableEq Worker]
    (M : OneToManyMarket Firm Worker) (m : OneToManyMatching M) (f : Firm) : ℝ :=
  M.firmUtil f (m.hired f)

def weakPref {Firm Worker : Type*} [Fintype Firm] [Fintype Worker] [DecidableEq Worker]
    (M : OneToManyMarket Firm Worker) (w : Worker) (a b : Option Firm) : Prop :=
  (M.wpref w).lt a b ∨ a = b

def IsFeasibleDeviation {Firm Worker : Type*} [Fintype Firm] [Fintype Worker]
    [DecidableEq Worker] (M : OneToManyMarket Firm Worker) (m : OneToManyMatching M)
    (f : Firm) (W' : Finset Worker) : Prop :=
  W'.card ≤ M.quota f ∧ ∀ w ∈ W', w ∉ m.hired f → (M.wpref w).lt (some f) (m.assign w)

def IsProfitableDeviation {Firm Worker : Type*} [Fintype Firm] [Fintype Worker]
    [DecidableEq Worker] (M : OneToManyMarket Firm Worker) (m : OneToManyMatching M)
    (f : Firm) (W' : Finset Worker) : Prop :=
  M.firmUtil f W' > firmPayoff M m f

def IsStable {Firm Worker : Type*} [Fintype Firm] [Fintype Worker] [DecidableEq Worker]
    (M : OneToManyMarket Firm Worker) (m : OneToManyMatching M) : Prop :=
  (∀ w, weakPref M w (m.assign w) none) ∧
    ∀ f W', ¬(IsFeasibleDeviation M m f W' ∧ IsProfitableDeviation M m f W')

/-- **Stable one-to-many matchings with coalitional stability.** Let `Firm` and `Worker`
be finite types. A market `M : OneToManyMarket Firm Worker` assigns each firm `f` a
positive quota (`∀ f, 0 < M.quota f`), a strict utility function
`M.firmUtil f : Finset Worker → ℝ` over sets of workers that is injective
(`M.firmUtil f S = M.firmUtil f T → S = T`) and responsive: for `w, w' ∉ W'`,
`M.firmUtil f (insert w' W') > M.firmUtil f (insert w W') ↔
M.firmUtil f {w'} > M.firmUtil f {w}`, and for `w ∉ W'`,
`M.firmUtil f (insert w W') > M.firmUtil f W' ↔ M.firmUtil f {w} > M.firmUtil f ∅`.
Each worker `w` has a strict total preference order `M.wpref w` (irreflexive, transitive,
total on distinct elements) over `Option Firm`, where `none` stands for being unmatched
and `(M.wpref w).lt a b` means `w` strictly prefers `a` to `b`. A matching
`m : OneToManyMatching M` assigns each worker `m.assign w : Option Firm` and each firm
a set `m.hired f : Finset Worker` with `(m.hired f).card ≤ M.quota f` and
`w ∈ m.hired f ↔ m.assign w = some f`. A coalitional deviation of `f` with
`W' : Finset Worker` is feasible when `W'.card ≤ M.quota f` and every `w ∈ W'`
with `w ∉ m.hired f` satisfies `(M.wpref w).lt (some f) (m.assign w)`, and profitable
when `M.firmUtil f W' > M.firmUtil f (m.hired f)`. `IsStable M m` holds when `m` is
individually rational for every worker (each `w` weakly prefers `m.assign w` to `none`)
and no firm `f` and set `W'` form a deviation that is both feasible and profitable.
The set `C` collects exactly the matchings `m` with `IsStable M m`: no existence of a
stable matching is asserted.

Source: Ce Liu, *Stability in repeated matching markets*, Theoretical Economics 18 (2023),
1711–1757, Section 2.1 (stage game), https://doi.org/10.3982/TE4898. -/
def_wanted stableOneToManyMatching {Firm Worker : Type*} [Fintype Firm] [Fintype Worker]
    [DecidableEq Worker] (M : OneToManyMarket Firm Worker) :
    {C : Set (OneToManyMatching M) // ∀ m, m ∈ C ↔ IsStable M m}

end MathlibExt.GameTheory.StableOneToManyMatchingWanted
