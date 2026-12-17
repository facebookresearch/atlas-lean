/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace WantedExt.Biology.AdequateContactMatrixWanted

open Matrix MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- The unweighted sum of all matrix entries. -/
noncomputable def entrySum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  ∑ a, ∑ b, M a b

/-- The weight of setting $k$: $r_k / \sum_{a,b} M^k_{ab}$, the effective-contact fraction $r_k$
divided by the unweighted entry sum of the setting matrix $M^k$ (real division, $x / 0 = 0$: the
weight is $0$ when the entry sum is $0$). Settings $0, 1, 2, 3$ denote households, schools,
workplaces and community. -/
noncomputable def settingWeight {ι : Type*} [Fintype ι]
    (Mk : Fin 4 → Matrix ι ι ℝ) (r : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  r k / entrySum (Mk k)

/-- The adequate contact matrix $\sum_k \omega_k M^k$, where $\omega_k = r_k / \sum_{a,b} M^k_{ab}$
is the setting weight (real division, $x / 0 = 0$). -/
noncomputable def adequateContactMatrix {ι : Type*} [Fintype ι]
    (Mk : Fin 4 → Matrix ι ι ℝ) (r : Fin 4 → ℝ) : Matrix ι ι ℝ :=
  ∑ k, settingWeight Mk r k • Mk k

/-- The force of infection on class $a$ for a contact matrix $M$, class sizes $N$, transmissibility
$\beta$ and prevalences $I$: $\beta \sum_b M_{ab} I_b / N_b$ (real division, $x / 0 = 0$: a class
with $N_b = 0$ contributes $0$). -/
noncomputable def forceOfInfection {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (N : ι → ℝ) (β : ℝ) (I : ι → ℝ) : ι → ℝ :=
  β • (M *ᵥ fun b => I b / N b)

/-- The new-infection matrix at the disease-free state ($S = N$): entries $\beta N_a M_{ab} / N_b$
(real division, $x / 0 = 0$: the entry is $0$ when $N_b = 0$). -/
noncomputable def infectionMatrix {ι : Type*}
    (M : Matrix ι ι ℝ) (N : ι → ℝ) (β : ℝ) : Matrix ι ι ℝ :=
  fun a b => β * N a * M a b / N b

/-- **Adequate contacts as a setting-weighted combination.** The setting matrices are the
aggregates of homogeneous mixing within households, schools, and workplaces; community
mixing has columns proportional to age-class sizes. Normalize each setting by its entry
sum, without population weights, to realize the prescribed effective-contact fractions.
The resulting matrix determines the force of infection, the disease-free next-generation
matrix, and `R₀`; `R0 M 1` is the existing definition of the spectral radius of `M`.

Age classes are finite and nonempty, populations and setting entry sums are positive,
transmissibility is nonnegative, and recovery is positive. Positive entry sums make the
normalization meaningful, including when a setting fraction is zero. Community and fully
homogeneous matrices have rank at most one, and rank exactly one when their coefficient
vector or contact rate is nonzero. The population-weighted comparison requires differing
ratios in two settings with positive effective-contact fractions; zero-weight settings
cannot affect the mixture. Positive rescalings of contacts are absorbed into transmissibility.

Source: L. Fumanelli, M. Ajelli, P. Manfredi, A. Vespignani and S. Merler,
"Inferring the structure of social contacts from demographic data in the analysis of
infectious diseases spread", PLoS Computational Biology 8(9) (2012), e1002673,
Materials and Methods, "Computing contact matrices" and "SIR model with heterogeneous
mixing patterns", Eq. (1). https://doi.org/10.1371/journal.pcbi.1002673 -/
theorem_wanted adequateContactMatrix_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (N : ι → ℝ) (hN : ∀ a, 0 < N a)
    (Mk : Fin 4 → Matrix ι ι ℝ) (hMk : ∀ k a b, 0 ≤ Mk k a b)
    (hentry : ∀ k, 0 < entrySum (Mk k))
    (r : Fin 4 → ℝ) (hr : ∀ k, 0 ≤ r k) (hrsum : ∑ k, r k = 1)
    (cC : ι → ℝ) (hcC : ∀ a, 0 ≤ cC a)
    (hcommunity : Mk 3 = Matrix.vecMulVec cC N)
    (β γ : ℝ) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    let ω := settingWeight Mk r
    let M := adequateContactMatrix Mk r
    let D := Matrix.diagonal N
    let F := infectionMatrix M N β
    let V := γ • (1 : Matrix ι ι ℝ)
    let K := F * V⁻¹
    (∀ k, ω k = r k / (∑ a, ∑ b, Mk k a b)) ∧
    (∀ k, 0 ≤ ω k ∧ ω k * (∑ a, ∑ b, Mk k a b) = r k) ∧
    M = ∑ k, ω k • Mk k ∧
    (∀ a b, 0 ≤ M a b ∧ M a b = ∑ k, ω k * Mk k a b) ∧
    entrySum M = 1 ∧
    (∀ (I : ℝ → ι → ℝ) t a,
      forceOfInfection M N β (I t) a = β * ∑ b, M a b * (I t b / N b)) ∧
    (∀ s : ℝ, 0 < s → ∀ I : ι → ℝ,
      forceOfInfection (s • M) N (β / s) I = forceOfInfection M N β I) ∧
    (∀ a b, Mk 3 a b = cC a * N b) ∧
    (Mk 3).rank ≤ 1 ∧
    (cC ≠ 0 → (Mk 3).rank = 1) ∧
    (∀ (ωp : Fin 4 → ℝ) (q : ℝ), 0 < q →
      (∀ k, ωp k * (∑ a, ∑ b, N a * Mk k a b) = q * r k) →
      (∃ k l, 0 < r k ∧ 0 < r l ∧
        (∑ a, ∑ b, N a * Mk k a b) / entrySum (Mk k) ≠
          (∑ a, ∑ b, N a * Mk l a b) / entrySum (Mk l)) →
      (∑ k, ωp k • Mk k) ≠ M) ∧
    HasFDerivAt (fun J : ι → ℝ => fun a => N a * forceOfInfection M N β J a)
      (Matrix.toLin' F).toContinuousLinearMap 0 ∧
    IsUnit D ∧
    F = β • (D * M * D⁻¹) ∧
    (∀ a b, K a b = (β / γ) * N a * M a b / N b) ∧
    K = (β / γ) • (D * M * D⁻¹) ∧
    spectrum ℂ ((D * M * D⁻¹).map (algebraMap ℝ ℂ)) =
      spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧
    R0 F V = (spectralRadius ℂ (K.map (algebraMap ℝ ℂ))).toReal ∧
    R0 F V = (β / γ) * R0 M 1 ∧
    (∀ c : ℝ, 0 ≤ c →
      let H : Matrix ι ι ℝ := fun _ b => c * N b / (∑ a, N a)
      H = Matrix.vecMulVec (fun _ => c / (∑ a, N a)) N ∧
      H.rank ≤ 1 ∧ (c ≠ 0 → H.rank = 1) ∧
      R0 H 1 = c ∧
      R0 (infectionMatrix H N β) V = β * c / γ)

end WantedExt.Biology.AdequateContactMatrixWanted
