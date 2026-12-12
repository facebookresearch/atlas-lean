/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Instances.Matrix

/-! # Woodward–Hoffmann orbital symmetry conservation and the Dewar–Zimmerman rule -/

@[expose] public section

namespace WantedExt.Chemistry.PotentialEnergySurfaces

/-- The aufbau closed shell with `M` doubly occupied orbitals of the one-electron matrix `A` is
gapped, `ε_M < ε_{M+1}` (eigenvalues `ε₁ ≤ ⋯ ≤ εₙ` listed with multiplicity as roots of the
characteristic polynomial): some energy `c`, not itself an eigenvalue, has exactly `M`
eigenvalues below it. -/
def HasClosedShellGap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : ℕ) : Prop :=
  ∃ c : ℝ, (A.charpoly.roots.filter (· < c)).card = M ∧ c ∉ A.charpoly.roots

/-- The occupied orbital space of `A` for `M` doubly occupied orbitals: the sum of the
eigenspaces of the eigenvalues `μ` with at most `M` eigenvalues (with multiplicity) `≤ μ`. Under
the gap condition `HasClosedShellGap A M` and for symmetric `A` this is the span of the
eigenvectors of the `M` lowest eigenvalues, the range of the occupied spectral projector. -/
noncomputable def occupiedSpace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : ℕ) :
    Submodule ℝ (Fin n → ℝ) :=
  ⨆ (μ : ℝ) (_ : (A.charpoly.roots.filter (· ≤ μ)).card ≤ M),
    Module.End.eigenspace (Matrix.toLin' A) μ

/-- For a finite-dimensional real representation `σ` of `C` on `X` and an orthogonal
representation `ρ` of `C` on `ℝⁿ`, the dimension of the space of `C`-equivariant linear maps
`X → ℝⁿ` with range inside the subspace `S`. When `S` is `ρ`-invariant and `σ` is irreducible,
this is the multiplicity of `σ` in `S` times `dim End_C(σ)`; so these numbers, for all `σ`,
determine the multiplicities of all irreducible representations in `S`. -/
noncomputable def equivariantHomDim {n : ℕ} {C : Type*} [Group C]
    (ρ : C →* Matrix.orthogonalGroup (Fin n) ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (σ : Representation ℝ C X) (S : Submodule ℝ (Fin n → ℝ)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {T : X →ₗ[ℝ] (Fin n → ℝ) |
    (∀ g : C, T ∘ₗ σ g = Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) ℝ) ∘ₗ T) ∧
      LinearMap.range T ≤ S})

/-- Part 1 (orbital symmetry conservation). Let `C` be a finite group with an orthogonal
representation `ρ` on `ℝⁿ`, and `s ↦ h(s)` a continuous family on `[0, 1]` of real symmetric
one-electron matrices commuting with every `ρ(g)`. Fix `1 ≤ M < n` and assume the gap condition
`ε_M(s) < ε_{M+1}(s)` for all `s ∈ [0, 1]`. Then the representation of `C` on the occupied space
`ran P(s)` has `s`-independent irreducible content: for every finite-dimensional real
representation `σ` of `C` (in particular every irreducible one) the dimension of
`Hom_C(σ, ran P(s))` is independent of `s`, equivalently the multiplicity of every irreducible
representation in `ran P(s)` is constant.

Sources: R. B. Woodward and Roald Hoffmann, *The Conservation of Orbital Symmetry*, Angewandte
Chemie International Edition in English 8 (1969) 781–853,
<https://doi.org/10.1002/anie.196907811>. -/
public theorem_wanted orbitalSymmetry_conserved {n : ℕ} {C : Type*} [Group C] [Fintype C]
    (ρ : C →* Matrix.orthogonalGroup (Fin n) ℝ) (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hsymm : ∀ s, (h s).IsSymm)
    (hcomm : ∀ (g : C) (s : ℝ), (ρ g : Matrix (Fin n) (Fin n) ℝ) * h s = h s * ρ g)
    (M : ℕ) (hM : 1 ≤ M) (hMn : M < n)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasClosedShellGap (h s) M)
    (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (σ : Representation ℝ C X) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      equivariantHomDim ρ σ (occupiedSpace (h s) M) =
        equivariantHomDim ρ σ (occupiedSpace (h s') M)

/-- Part 1, corollary (symmetry-forbidden reactions). In the setting of
`orbitalSymmetry_conserved`, but assuming the gap only at the reactant `s = 0` and the product
`s = 1`: if the occupied spaces at `s = 0` and `s = 1` differ in the irreducible content seen by
some representation `σ`, then the gap closes at some `s ∈ [0, 1]`.

Sources: R. B. Woodward and Roald Hoffmann, *The Conservation of Orbital Symmetry*, Angewandte
Chemie International Edition in English 8 (1969) 781–853,
<https://doi.org/10.1002/anie.196907811>. -/
public theorem_wanted gap_closes_of_symmetry_mismatch {n : ℕ} {C : Type*} [Group C]
    [Fintype C] (ρ : C →* Matrix.orthogonalGroup (Fin n) ℝ) (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hsymm : ∀ s, (h s).IsSymm)
    (hcomm : ∀ (g : C) (s : ℝ), (ρ g : Matrix (Fin n) (Fin n) ℝ) * h s = h s * ρ g)
    (M : ℕ) (hM : 1 ≤ M) (hMn : M < n)
    (hgap₀ : HasClosedShellGap (h 0) M) (hgap₁ : HasClosedShellGap (h 1) M)
    (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (σ : Representation ℝ C X)
    (hdiff : equivariantHomDim ρ σ (occupiedSpace (h 0) M) ≠
      equivariantHomDim ρ σ (occupiedSpace (h 1) M)) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ¬ HasClosedShellGap (h s) M

/-- The cyclic Hückel matrix `h = α I + β A` of a ring of `n` orbitals with resonance signs
`σ_i ∈ {±1}`: `A_{i,i+1} = A_{i+1,i} = σ_i` (indices modulo `n`, via `finRotate`) and all other
entries `0`. For `n ≥ 3` neighbouring indices are adjacent in only one way. -/
noncomputable def cyclicHuckelMatrix (n : ℕ) (α β : ℝ) (σ : Fin n → ℤˣ) :
    Matrix (Fin n) (Fin n) ℝ :=
  α • (1 : Matrix (Fin n) (Fin n) ℝ) + β • Matrix.of fun i j =>
    if j = finRotate n i then ((σ i : ℤ) : ℝ)
    else if i = finRotate n j then ((σ j : ℤ) : ℝ) else 0

/-- Part 2 (Dewar–Zimmerman rule). Let `n ≥ 3`, `α ∈ ℝ`, `β < 0` and signs `σ_i ∈ {±1}`; the
array is of Hückel type if `∏ σ_i = 1` and of Möbius type if `∏ σ_i = -1`.
* The type is invariant under sign changes `d_i ∈ {±1}` of the basis orbitals:
  `D h D = h'` with signs `σ'_i = d_i σ_i d_{i+1}` and `∏ σ'_i = ∏ σ_i`.
* The eigenvalues (with multiplicity) are `α + 2β cos(2πk/n)` (Hückel) and
  `α + 2β cos((2k+1)π/n)` (Möbius), `k = 0, …, n-1`.
* For even `N` with `2 ≤ N ≤ 2n - 2`, the aufbau configuration of `N` electrons is a gapped
  closed shell, `ε_{N/2} < ε_{N/2+1}`, iff `N ≡ 2 (mod 4)` for Hückel type or `N ≡ 0 (mod 4)`
  for Möbius type; otherwise the highest occupied level `μ` is a degenerate pair (multiplicity
  exactly `2`, with `N/2 - 1` levels below it) holding two electrons.

Sources: M. J. S. Dewar, *A molecular orbital theory of organic chemistry—VIII*, Tetrahedron 22
(1966) 75–92, <https://doi.org/10.1016/s0040-4020(01)82171-2>; Howard E. Zimmerman, *On
Molecular Orbital Correlation Diagrams, the Occurrence of Möbius Systems in Cyclization
Reactions, and Factors Controlling Ground- and Excited-State Reactions. I*, Journal of the
American Chemical Society 88 (1966) 1564–1565, <https://doi.org/10.1021/ja00959a052>. -/
public theorem_wanted dewarZimmerman_rule (n : ℕ) (hn : 3 ≤ n) (α β : ℝ) (hβ : β < 0)
    (σ : Fin n → ℤˣ) :
    (∀ d : Fin n → ℤˣ,
      Matrix.diagonal (fun i => ((d i : ℤ) : ℝ)) * cyclicHuckelMatrix n α β σ *
          Matrix.diagonal (fun i => ((d i : ℤ) : ℝ)) =
        cyclicHuckelMatrix n α β (fun i => d i * σ i * d (finRotate n i)) ∧
      ∏ i, (d i * σ i * d (finRotate n i)) = ∏ i, σ i) ∧
    (∏ i, σ i = 1 → (cyclicHuckelMatrix n α β σ).charpoly.roots =
      (Multiset.range n).map fun k : ℕ => α + 2 * β * Real.cos (2 * Real.pi * k / n)) ∧
    (∏ i, σ i = -1 → (cyclicHuckelMatrix n α β σ).charpoly.roots =
      (Multiset.range n).map fun k : ℕ => α + 2 * β * Real.cos ((2 * k + 1) * Real.pi / n)) ∧
    ∀ N : ℕ, Even N → 2 ≤ N → N ≤ 2 * n - 2 →
      (HasClosedShellGap (cyclicHuckelMatrix n α β σ) (N / 2) ↔
        (∏ i, σ i = 1 ∧ N % 4 = 2) ∨ (∏ i, σ i = -1 ∧ N % 4 = 0)) ∧
      (¬ HasClosedShellGap (cyclicHuckelMatrix n α β σ) (N / 2) →
        ∃ μ : ℝ,
          Polynomial.rootMultiplicity μ (cyclicHuckelMatrix n α β σ).charpoly = 2 ∧
          ((cyclicHuckelMatrix n α β σ).charpoly.roots.filter (· < μ)).card = N / 2 - 1)

end WantedExt.Chemistry.PotentialEnergySurfaces
