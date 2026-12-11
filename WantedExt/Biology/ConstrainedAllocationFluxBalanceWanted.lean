/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Order.Filter.Extr

/-! # Constrained allocation flux balance analysis -/

@[expose] public section

namespace WantedExt.Biology.ConstrainedAllocationFluxBalanceWanted

open MathlibExt.Biology.Dynamics.SystemsBiology (fbaFeasible)

/-- The constrained allocation flux balance analysis (CAFBA) problem on a finite metabolic
network with real flux bounds: maximize the biomass flux over steady-state fluxes with
nonnegative carbon intake and proteome allocation
`wC * v carbon + ∑ i ∈ E, w i * |v i| + wR * v biomass = φmax`.
The supplied reaction classification makes `E` exactly the enzyme-catalysed reactions
excluding transports, exchanges, carbon intake pathways, carbon intake, biomass and ATP
maintenance. Carbon, ribosomal and enzyme weights are nonnegative; enzymatic fluxes may
be reversible.

The requested set contains exactly the feasible maximizers and may be empty. Its
specification also identifies the allocation equality with the sector sum rule
`φC + φE + φR + φQ = 1`, where each growth-dependent sector is its baseline plus the
corresponding increment and `φmax = 1 - φQ - φC₀ - φE₀ - φR₀`.

Source: M. Mori, T. Hwa, O. C. Martin, A. De Martino and E. Marinari,
"Constrained allocation flux balance analysis", PLOS Computational Biology 12 (2016),
e1004913, https://doi.org/10.1371/journal.pcbi.1004913, Model, Eqs. (1)–(3), (5)–(6),
(8)–(9), (11)–(12); Materials and Methods, "Optimization problem", Eqs. (15)–(20)
and the description of reactions entering the enzyme sum. -/
public def_wanted constrainedAllocationFluxBalance (m n : ℕ)
    (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → ℝ) (hBounds : ℓ ≤ u)
    (biomass carbon atpMaintenance : Fin n)
    (enzymeCatalysed transports exchanges carbonPathways E : Finset (Fin n))
    (hE : ∀ i, i ∈ E ↔ i ∈ enzymeCatalysed ∧ i ∉ transports ∧ i ∉ exchanges ∧
      i ∉ carbonPathways ∧ i ≠ carbon ∧ i ≠ biomass ∧ i ≠ atpMaintenance)
    (wC wR : ℝ) (w : Fin n → ℝ)
    (hwC : 0 ≤ wC) (hwR : 0 ≤ wR) (hw : ∀ i ∈ E, 0 ≤ w i)
    (φQ φC₀ φE₀ φR₀ φmax : ℝ)
    (hφmax : φmax = 1 - φQ - φC₀ - φE₀ - φR₀) :
    let ΔφC := fun v : Fin n → ℝ => wC * v carbon
    let ΔφE := fun v : Fin n → ℝ => ∑ i ∈ E, w i * |v i|
    let ΔφR := fun v : Fin n → ℝ => wR * v biomass
    let feasible : Set (Fin n → ℝ) :=
      {v | v ∈ fbaFeasible S ℓ u 0 ∧ 0 ≤ v carbon ∧
        ΔφC v + ΔφE v + ΔφR v = φmax}
    {optimalFluxes : Set (Fin n → ℝ) //
      (∀ v, v ∈ optimalFluxes ↔ v ∈ feasible ∧
        IsMaxOn (fun v : Fin n → ℝ => v biomass) feasible v) ∧
      (∀ v : Fin n → ℝ, ΔφC v + ΔφE v + ΔφR v = φmax ↔
        (φC₀ + ΔφC v) + (φE₀ + ΔφE v) + (φR₀ + ΔφR v) + φQ = 1)}

end WantedExt.Biology.ConstrainedAllocationFluxBalanceWanted
