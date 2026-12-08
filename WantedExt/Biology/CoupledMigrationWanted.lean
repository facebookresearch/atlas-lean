/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.BdDbMoran
public import Domains.Biology.Ecology.DeathBirthMoran
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Defs

@[expose] public section

namespace WantedExt.Biology.CoupledMigrationWanted

open Finset
open Domains.Biology.Ecology.BdDbMoran (replacementMatrix bdMatrix dbMatrix)
open Domains.Biology.Ecology.DeathBirthMoran (fitness)

/-- The fixed size `Nᵢ` of patch `i`: the individuals `v` with `patch v = i`. -/
def patchCard {P V : Type*} [Fintype V] [DecidableEq P]
    (patch : V → P) (i : P) : ℕ :=
  (Finset.univ.filter (fun v => patch v = i)).card

/-- The number `nᵢ` of mutants in patch `i` in state `S`. -/
def patchMutantCard {P V : Type*} [DecidableEq P]
    (patch : V → P) (S : Finset V) (i : P) : ℕ :=
  (S.filter (fun v => patch v = i)).card

/-- The collective birth parameter `r * nᵢ + (Nᵢ - nᵢ)` of patch `i` in state `S`. -/
noncomputable def collectiveBirth {P V : Type*} [Fintype V] [DecidableEq P]
    (patch : V → P) (r : ℝ) (S : Finset V) (i : P) : ℝ :=
  r * (patchMutantCard patch S i : ℝ) +
    ((patchCard patch i : ℝ) - (patchMutantCard patch S i : ℝ))

/-- The collective death parameter `t * nᵢ + (Nᵢ - nᵢ)` of patch `i` in state `S`. -/
noncomputable def collectiveDeath {P V : Type*} [Fintype V] [DecidableEq P]
    (patch : V → P) (t : ℝ) (S : Finset V) (i : P) : ℝ :=
  t * (patchMutantCard patch S i : ℝ) +
    ((patchCard patch i : ℝ) - (patchMutantCard patch S i : ℝ))

/-- The migration denominator `∑ k, w i k * Nₖ` for patch `i`. -/
noncomputable def migDenom {P V : Type*} [Fintype P] [Fintype V] [DecidableEq P]
    (patch : V → P) (w : Matrix P P ℝ) (i : P) : ℝ :=
  ∑ k, w i k * (patchCard patch k : ℝ)

/-- The weight matrix on the `N` individuals: an individual of patch `i` sends to
each individual of its own patch with `(1 - λ) / Nᵢ`, and to each individual of
patch `j ≠ i` with `λ * w i j / ∑ k, w i k * Nₖ`. -/
noncomputable def metapopWeight {P V : Type*} [Fintype P] [Fintype V] [DecidableEq P]
    (patch : V → P) (w : Matrix P P ℝ) (lam : ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v =>
    if patch u = patch v then (1 - lam) / (patchCard patch (patch u) : ℝ)
    else lam * w (patch u) (patch v) / migDenom patch w (patch u)

/-- Two-stage dispersal of the MBBdd update: with `1 - λ` stay and replace uniformly
in the parent patch, with `λ` migrate to patch `j` with `w i j * Nⱼ / ∑ k, w i k * Nₖ`
and replace uniformly there. -/
noncomputable def mbbddDispersal {P V : Type*} [Fintype P] [Fintype V] [DecidableEq P]
    (patch : V → P) (w : Matrix P P ℝ) (lam : ℝ) (u v : V) : ℝ :=
  (if patch u = patch v then (1 - lam) / (patchCard patch (patch u) : ℝ) else 0) +
    lam * ((w (patch u) (patch v) * (patchCard patch (patch v) : ℝ) /
      migDenom patch w (patch u)) / (patchCard patch (patch v) : ℝ))

/-- Two-stage sourcing of the MDDbb update: with `1 - λ` the parent is uniform in the
dying patch, with `λ` the source patch `j` is chosen with
`w i j * Nⱼ / ∑ k, w i k * Nₖ` and the parent uniformly there. -/
noncomputable def mddbbSource {P V : Type*} [Fintype P] [Fintype V] [DecidableEq P]
    (patch : V → P) (w : Matrix P P ℝ) (lam : ℝ) (v u : V) : ℝ :=
  (if patch v = patch u then (1 - lam) / (patchCard patch (patch v) : ℝ) else 0) +
    lam * ((w (patch v) (patch u) * (patchCard patch (patch u) : ℝ) /
      migDenom patch w (patch v)) / (patchCard patch (patch u) : ℝ))

/-- Pair weights of the coupled-migration MBBdd update: patch `i` with its collective
birth parameter over the total, individual `u` with its birth parameter over its patch,
times the dispersal to `v`. -/
noncomputable def mbbddWeight {P V : Type*} [Fintype P] [Fintype V]
    [DecidableEq P] [DecidableEq V]
    (patch : V → P) (w : Matrix P P ℝ) (lam r : ℝ)
    (S : Finset V) (u v : V) : ℝ :=
  (collectiveBirth patch r S (patch u) / (∑ i, collectiveBirth patch r S i)) *
    (fitness r S u / collectiveBirth patch r S (patch u)) *
    mbbddDispersal patch w lam u v

/-- Pair weights of the coupled-migration MDDbb update: patch `i` with its collective
death parameter over the total, individual `v` with its death parameter over its patch,
times the sourcing of `u` given `v`. -/
noncomputable def mddbbWeight {P V : Type*} [Fintype P] [Fintype V]
    [DecidableEq P] [DecidableEq V]
    (patch : V → P) (w : Matrix P P ℝ) (lam t : ℝ)
    (S : Finset V) (u v : V) : ℝ :=
  (collectiveDeath patch t S (patch v) / (∑ i, collectiveDeath patch t S i)) *
    (fitness t S v / collectiveDeath patch t S (patch v)) *
    mddbbSource patch w lam v u

/-- Transition matrix of the MBBdd update on mutant sets. -/
noncomputable def mbbddMatrix {P V : Type*} [Fintype P] [Fintype V]
    [DecidableEq P] [DecidableEq V]
    (patch : V → P) (w : Matrix P P ℝ) (lam r : ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  replacementMatrix (mbbddWeight patch w lam r)

/-- Transition matrix of the MDDbb update on mutant sets. -/
noncomputable def mddbbMatrix {P V : Type*} [Fintype P] [Fintype V]
    [DecidableEq P] [DecidableEq V]
    (patch : V → P) (w : Matrix P P ℝ) (lam t : ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  replacementMatrix (mddbbWeight patch w lam t)

/-- **Coupled-migration updates are Bd, Db or neutral on the weighted graph of
individuals** (Yagoobi, Sharma and Traulsen 2023, Appendix C). Patches carry
well-mixed subpopulations of fixed sizes `Nᵢ` with `nᵢ` mutants, connected by
`w i j ≥ 0` with `w i i = 0`; `N = ∑ i, Nᵢ` and `n = ∑ i, nᵢ`. Mutants have birth
parameter `r` and death parameter `t`. Each birth-first step (MBBdd/Mbbdd) chooses
patch `i` with its collective birth parameter `r * nᵢ + (Nᵢ - nᵢ)` over the total
(uniformly over individuals when neutral), then an individual of it with its birth
parameter; each death-first step (MDDbb/Mddbb) chooses patch `i` with its collective
death parameter `t * nᵢ + (Nᵢ - nᵢ)` over the total (uniformly over individuals when
neutral), then an individual to die with its death parameter. With `1 - λ` the
offspring stays in (birth-first) or comes from (death-first) a uniform individual of
patch `i`; with `λ` it migrates to/from `j` with `w i j * Nⱼ / ∑ k, w i k * Nₖ` and
a uniform individual there. Birth-first updating is Bd updating and death-first
updating is Db updating on the `N` individuals with the weights of `metapopWeight`,
which sum to `1` over all recipients; with neutral first-event parameters (`r = 1`,
`t = 1`) these are the completely neutral models. Finiteness, positive patch sizes,
`0 ≤ λ ≤ 1`, `0 < r`, `0 < t` and positive migration denominators are the source's
standing conditions, made explicit here.

Source: S. Yagoobi, N. Sharma and A. Traulsen, "Categorizing update mechanisms
for graph-structured metapopulations", J. R. Soc. Interface 20 (2023) 20220769,
Appendix C, https://doi.org/10.1098/rsif.2022.0769. -/
public theorem_wanted coupledMigration_eq_bd_db {P V : Type*} [Fintype P]
    [DecidableEq P] [Fintype V] [DecidableEq V] [Nonempty V]
    (patch : V → P) (w : Matrix P P ℝ) (lam r t : ℝ)
    (hN : ∀ i, 0 < patchCard patch i)
    (hw : ∀ i j, 0 ≤ w i j) (hdiag : ∀ i, w i i = 0)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hr : 0 < r) (ht : 0 < t)
    (hdenom : ∀ i, 0 < migDenom patch w i) :
    (∀ u, ∑ v, metapopWeight patch w lam u v = 1) ∧
    mbbddMatrix patch w lam r = bdMatrix (metapopWeight patch w lam) r ∧
    mddbbMatrix patch w lam t = dbMatrix (metapopWeight patch w lam) t ∧
    mbbddMatrix patch w lam 1 = bdMatrix (metapopWeight patch w lam) 1 ∧
    mddbbMatrix patch w lam 1 = dbMatrix (metapopWeight patch w lam) 1

end WantedExt.Biology.CoupledMigrationWanted
