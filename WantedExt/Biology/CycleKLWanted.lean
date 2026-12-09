/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ComplexBalanced
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Cycle-KL decomposition for complex-balanced reaction networks

Complexes are the existing network's source and product vectors. Matrix entries use
target-row, source-column orientation; parallel reactions are added, and self-reactions
cancel from the generator. The forward shifted distribution at `i` has the activity at
`σ i`, so its logarithmic ratio agrees with the edge `i → σ i`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace MathlibExt.Biology.Dynamics.ComplexBalanced

namespace ReactionNetwork

/-- The complex generator descaled by the equilibrium source monomials. -/
noncomputable def descaledAdjacency {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (cstar : S → ℝ) :
    Matrix N.complexes N.complexes ℝ :=
  fun j i => ∑ r, N.rate k cstar r *
    ((if N.src r = i.val ∧ N.prod r = j.val then 1 else 0) -
      (if N.src r = i.val ∧ i = j then 1 else 0))

/-- Relative complex activity `exp ⟨log c - log cstar, Y_i⟩`. -/
noncomputable def complexActivity {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (cstar c : S → ℝ) (i : N.complexes) : ℝ :=
  Real.exp (∑ s, (Real.log (c s) - Real.log (cstar s)) * (i.val s : ℝ))

/-- Escape field: minus the transpose of the descaled complex generator, pushed to species. -/
noncomputable def escapeField {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) [Fintype N.complexes]
    (k : ρ → ℝ) (cstar c : S → ℝ) (s : S) : ℝ :=
  -∑ j, (j.val s : ℝ) *
    ∑ i, N.descaledAdjacency k cstar i j * N.complexActivity cstar c i

end ReactionNetwork

/-- The partial generator `P_V - I_V`; the cycle condition is stated separately. -/
noncomputable def cycleAdjacency {C : Type*} [DecidableEq C]
    (V : Finset C) (σ : Equiv.Perm C) :
    Matrix C C ℝ :=
  fun j i => if i ∈ V then
    (if σ i = j then 1 else 0) - (if i = j then 1 else 0) else 0

/-- Activity normalized on a finite cycle, extended by zero off its vertices. -/
noncomputable def cycleProbability {C : Type*} [DecidableEq C]
    (V : Finset C) (a : C → ℝ) : C → ℝ :=
  fun i => if i ∈ V then a i / (∑ j ∈ V, a j) else 0

/-- Mathlib's KL divergence between normalized activity and its permuted distribution,
on the discrete measurable space of complexes. -/
noncomputable def cycleKL {C : Type*} [Fintype C] [DecidableEq C]
    (V : Finset C) (a : C → ℝ) (σ : Equiv.Perm C) : ℝ≥0∞ :=
  letI : MeasurableSpace C := ⊤
  let p := cycleProbability V a
  let μ : Measure C := ∑ i, ENNReal.ofReal (p i) • Measure.dirac i
  let ν : Measure C := ∑ i, ENNReal.ofReal (p (σ i)) • Measure.dirac i
  InformationTheory.klDiv μ ν

/-- **Cycle-KL decomposition of entropy change.** A finite mass-action network with
positive rate constants and a positive complex-balanced equilibrium has a finite
decomposition of its descaled generator into directed cycle generators with positive
stationary currents. The decomposition is independent of the current concentrations;
the cycle family may be empty. Under detailed balance the decomposition uses only two-cycles.

At every positive concentration, the Horn–Jackson entropy rate is the negative sum
of the cycle logarithmic sums, equivalently the cycle masses times their normalized
KL divergences. Every relaxation contribution is nonpositive. Escape uses the inverse
shift and every contribution is nonnegative; detailed balance makes the rates opposite.
KL finiteness and probability normalization are included explicitly.

Adding `∑ s, cstar s` to `ReactionNetwork.pseudoHelmholtz cstar` gives the normalized
Poisson relative entropy and does not change its derivative. Smith's discussion of antisymmetric
gradients and integer hyperflows outside complex balance is contextual; the result
here concerns the complex-balanced cycle decomposition and its time reversal.

Source: E. Smith, "Intrinsic and extrinsic thermodynamics for stochastic population
processes with multi-level large-deviation structure", *Entropy* 22(10) (2020), 1137,
https://doi.org/10.3390/e22101137, §§4.1–4.1.3 and 5.1–5.1.3, especially Eqs. 50–59. -/
theorem_wanted exists_cycle_kl_decomposition
    {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) [Fintype N.complexes]
    (k : ρ → ℝ) (cstar : S → ℝ)
    (hk : ∀ r, 0 < k r) (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) :
    let A := N.descaledAdjacency k cstar
    (∀ i, ∑ j, A j i = 0) ∧
    (∀ j, ∑ i, A j i = 0) ∧
    (∀ (x : ℝ → S → ℝ) (t : ℝ),
      HasDerivAt x (N.massActionField k (x t)) t → (∀ s, 0 < x t s) →
      HasDerivAt (fun u => ReactionNetwork.pseudoHelmholtz cstar (x u) + ∑ s, cstar s)
        (N.helmholtzRate k cstar (x t)) t) ∧
    (∀ (x : ℝ → S → ℝ) (t : ℝ),
      HasDerivAt x (N.escapeField k cstar (x t)) t → (∀ s, 0 < x t s) →
      HasDerivAt (fun u => ReactionNetwork.pseudoHelmholtz cstar (x u) + ∑ s, cstar s)
        (∑ s, (Real.log (x t s) - Real.log (cstar s)) *
          N.escapeField k cstar (x t) s) t) ∧
    ∃ (m : ℕ) (V : Fin m → Finset N.complexes)
      (σ : Fin m → Equiv.Perm N.complexes) (current : Fin m → ℝ),
      (∀ α, 0 < current α) ∧
      (∀ α, 2 ≤ (V α).card ∧ (σ α).IsCycleOn (↑(V α)) ∧
        (∀ i, i ∉ V α → σ α i = i) ∧
        (∀ i ∈ V α, N.Reacts i.val (σ α i).val)) ∧
      A = ∑ α, current α • cycleAdjacency (V α) (σ α) ∧
      (A.transpose = A → ∀ α, (V α).card = 2) ∧
      ∀ (c : S → ℝ), (∀ s, 0 < c s) →
        let a := N.complexActivity cstar c
        let Z := fun α => ∑ i ∈ V α, a i
        let rel := N.helmholtzRate k cstar c
        let esc := ∑ s, (Real.log (c s) - Real.log (cstar s)) *
          N.escapeField k cstar c s
        (∀ s, N.massActionField k c s =
          ∑ j, (j.val s : ℝ) * ∑ i, A j i * a i) ∧
        (∀ α, 0 < Z α ∧
          (∀ i ∈ V α, 0 < cycleProbability (V α) a i) ∧
          (∑ i, cycleProbability (V α) a i) = 1 ∧
          cycleKL (V α) a (σ α) ≠ ⊤ ∧
          cycleKL (V α) a (σ α).symm ≠ ⊤ ∧
          (∑ i ∈ V α, a i * Real.log (a i / a (σ α i))) =
            Z α * (cycleKL (V α) a (σ α)).toReal ∧
          (∑ i ∈ V α, a i * Real.log (a i / a ((σ α).symm i))) =
            Z α * (cycleKL (V α) a (σ α).symm).toReal ∧
          -(current α * Z α * (cycleKL (V α) a (σ α)).toReal) ≤ 0 ∧
          0 ≤ current α * Z α * (cycleKL (V α) a (σ α).symm).toReal) ∧
        rel = -∑ α, current α *
          ∑ i ∈ V α, a i * Real.log (a i / a (σ α i)) ∧
        rel = -∑ α, current α * Z α * (cycleKL (V α) a (σ α)).toReal ∧
        rel ≤ 0 ∧
        esc = ∑ α, current α *
          ∑ i ∈ V α, a i * Real.log (a i / a ((σ α).symm i)) ∧
        esc = ∑ α, current α * Z α * (cycleKL (V α) a (σ α).symm).toReal ∧
        0 ≤ esc ∧
        (A.transpose = A → esc = -rel)

end MathlibExt.Biology.Dynamics.ComplexBalanced
