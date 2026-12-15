/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

@[expose] public section

namespace WantedExt.Biology.ReducedCoordinatesWanted

open Matrix MeasureTheory

/-- `(B, L)` is a conserved-pool presentation of the real matrix `N` (finite index types `M`,
`R`): the columns of `B` form a basis of the stoichiometric subspace `im N`, and the rows of
`L` form a basis of the left kernel of `N`. -/
def IsConservedPoolPresentation {M R : Type*} [Fintype M] [Fintype R]
    {q p : ℕ} (N : Matrix M R ℝ) (B : Matrix M (Fin q) ℝ)
    (L : Matrix (Fin p) M ℝ) : Prop :=
  LinearIndependent ℝ B.col ∧
    Submodule.span ℝ (Set.range B.col) = LinearMap.range N.mulVecLin ∧
    LinearIndependent ℝ L.row ∧
    Submodule.span ℝ (Set.range L.row) = LinearMap.ker N.transpose.mulVecLin

/-- **Reduced stoichiometric matrix and coordinates of a conservation class, as a statement.**
For a finite real stoichiometric matrix
of rank `q` with `p = |M| - q`, every conserved-pool presentation gives a unique reduced
matrix of rank `q`. Conservation relations annihilate the stoichiometric subspace, which
is exactly their common kernel. For every reference concentration `s_ref`, reduced
coordinates give an affine bijection onto the class with totals `T = L *ᵥ s_ref`.
The full and reduced matrices have the same flux kernel, and pool totals are constant
along absolutely continuous solutions of the stoichiometric ODE. Invertible changes of
both bases transform the reduced matrix and totals without changing the class. The
zero-dimensional cases give a singleton class when `q = 0` and an invertible coordinate
map with no pools when `p = 0`.

The dynamic clause is stated on every closed interval `[a, b]`, with `a ≤ b` and the ODE
holding almost everywhere with respect to Lebesgue measure. Concentrations range over
all of `ℝ^M`; no positivity or nonempty-index assumption is imposed. Smallbone et al. build
their link matrix, which plays the role of `B`, from the linearly independent rows of `N ε'`
and report Reder's stoichiometric version `N = L' N_r'`, with `N_r'` the linearly independent
rows of `N`; here `B` is any basis of `im N` and `L` any basis of the left kernel.

Source: K. Smallbone, E. Simeonidis, N. Swainston and P. Mendes,
"Towards a genome-scale kinetic model of cellular metabolism", BMC Systems Biology 4
(2010), article 6, doi:10.1186/1752-0509-4-6, Methods, "Control analysis", equations
(5)–(7) and the paragraph after equation (11). -/
theorem_wanted exists_reduced_stoichiometric_matrix {M R : Type*}
    [Fintype M] [Fintype R]
    (N : Matrix M R ℝ) (q p : ℕ) (hq : N.rank = q)
    (hp : p = Fintype.card M - q) (B : Matrix M (Fin q) ℝ)
    (L : Matrix (Fin p) M ℝ) (hBL : IsConservedPoolPresentation N B L) :
    ∃ NR : Matrix (Fin q) R ℝ,
      N = B * NR ∧
      (∀ NR' : Matrix (Fin q) R ℝ, N = B * NR' → NR' = NR) ∧
      NR.rank = q ∧
      L * B = 0 ∧
      LinearMap.ker L.mulVecLin = LinearMap.range N.mulVecLin ∧
      LinearMap.range N.mulVecLin = LinearMap.range B.mulVecLin ∧
      (∀ s_ref : M → ℝ,
        (∃ f : (Fin q → ℝ) →ᵃ[ℝ] (M → ℝ),
          (∀ z, f z = s_ref + B *ᵥ z) ∧
          Set.BijOn f Set.univ {s | L *ᵥ s = L *ᵥ s_ref}) ∧
        {s | L *ᵥ s = L *ᵥ s_ref} =
          {s | s - s_ref ∈ LinearMap.range N.mulVecLin}) ∧
      (∀ v : R → ℝ, N *ᵥ v = 0 ↔ NR *ᵥ v = 0) ∧
      (∀ v : R → ℝ, L *ᵥ (N *ᵥ v) = 0) ∧
      (∀ (a b : ℝ) (s : ℝ → M → ℝ) (v : ℝ → R → ℝ)
          (hab : a ≤ b) (hs : AbsolutelyContinuousOnInterval s a b)
          (hode : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasDerivAt s (N *ᵥ v t) t),
        ∀ t ∈ Set.Icc a b, L *ᵥ s t = L *ᵥ s a) ∧
      (∀ (B' : Matrix M (Fin q) ℝ) (L' : Matrix (Fin p) M ℝ),
        IsConservedPoolPresentation N B' L' →
        ∃ (P : Matrix (Fin q) (Fin q) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ),
          IsUnit P ∧ IsUnit Q ∧ B' = B * P ∧
          (∀ NR' : Matrix (Fin q) R ℝ, N = B' * NR' → NR' = P⁻¹ * NR) ∧
          L' = Q * L ∧
          (∀ s_ref : M → ℝ,
            L' *ᵥ s_ref = Q *ᵥ (L *ᵥ s_ref) ∧
            {s | L' *ᵥ s = L' *ᵥ s_ref} = {s | L *ᵥ s = L *ᵥ s_ref})) ∧
      (q = 0 → IsEmpty (Fin q) ∧
        ∀ s_ref : M → ℝ, {s | L *ᵥ s = L *ᵥ s_ref} = {s_ref}) ∧
      (p = 0 → IsEmpty (Fin p) ∧ Function.Bijective B.mulVecLin)

end WantedExt.Biology.ReducedCoordinatesWanted
