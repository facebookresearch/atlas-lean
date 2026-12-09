/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Biology.InvalidInstrumentIdentificationWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

/-- A pair `θ = (α, β)` is admissible for `γ`, `Γ` and the bound `U` when it solves the
reduced-form equation `Γ j = α j + γ j * β` for every instrument `j` and has fewer than `U`
invalid instruments, that is, fewer than `U` indices `j` with `α j ≠ 0`. -/
def Admissible {L : ℕ} (γ Γ : Fin L → ℝ) (U : ℕ)
    (θ : (Fin L → ℝ) × ℝ) : Prop :=
  (∀ j, Γ j = θ.1 j + γ j * θ.2) ∧ (Function.support θ.1).ncard < U

/-- A set `C` of instruments is a candidate with value `q` when it has `L - U + 1` elements
(truncated subtraction) and the single-instrument ratio `ratioEstimate γ Γ j = Γ j / γ j`
equals `q` for every `j ∈ C` (with the convention `x / 0 = 0`). -/
def Candidate {L : ℕ} (γ Γ : Fin L → ℝ) (U : ℕ)
    (C : Finset (Fin L)) (q : ℝ) : Prop :=
  C.card = L - U + 1 ∧ ∀ j ∈ C, ratioEstimate γ Γ j = q

/-- **Identification with some invalid instruments** (Kang, Zhang, Cai and Small).
For the population moments `G = E[ZᵀZ]`, `zD = E[ZᵀD]`, and `zY = E[ZᵀY]`,
full rank of `G` and `G γ = zD` reduce the moment equation to
`Γ = α + γ β`, where `Γ = G⁻¹ zY`. The linear structural model
`Y = Z α + D β + ε` with `E[ε | Z] = 0` supplies the moment condition
`zY - G α - β zD = 0`; the statement is formulated at this population-moment level.
An instrument is invalid exactly when its entry of `α` is nonzero.

Given `1 ≤ U ≤ L`, nonzero entries of `γ`, and a solution with fewer than `U`
invalid instruments, the admissible solution is unique if and only if all
subsets of size `L - U + 1` with a common ratio have the same ratio. Under
`U ≤ L / 2` uniqueness always holds. Uniqueness of the causal coefficient
is equivalent to uniqueness of the vector of direct instrument effects.
All qualifying subsets and all admissible alternatives are quantified over.

Source: H. Kang, A. Zhang, T. T. Cai and D. S. Small,
"Instrumental Variables Estimation With Some Invalid Instruments and its
Application to Mendelian Randomization", JASA 111 (2016), 132–144,
https://doi.org/10.1080/01621459.2014.994705. -/
public theorem_wanted identification_iff_consistent {L : ℕ}
    (G : Matrix (Fin L) (Fin L) ℝ) (zD zY γ α : Fin L → ℝ) (β : ℝ) (U : ℕ)
    (hG : G.det ≠ 0) (hfirst : G.mulVec γ = zD) (hγ : ∀ j, γ j ≠ 0)
    (hUpos : 1 ≤ U) (hUL : U ≤ L)
    (hmoment : zY - G.mulVec α - β • zD = 0)
    (hs : (Function.support α).ncard < U) :
    let Γ := G⁻¹.mulVec zY
    (∀ (a : Fin L → ℝ) (b : ℝ),
      zY - G.mulVec a - b • zD = 0 ↔ ∀ j, Γ j = a j + γ j * b) ∧
    ((∃! θ : (Fin L → ℝ) × ℝ, Admissible γ Γ U θ) ↔
      ∀ (C C' : Finset (Fin L)) (q q' : ℝ),
        Candidate γ Γ U C q → Candidate γ Γ U C' q' → q = q') ∧
    (U ≤ L / 2 → ∃! θ : (Fin L → ℝ) × ℝ, Admissible γ Γ U θ) ∧
    ((∀ θ : (Fin L → ℝ) × ℝ, Admissible γ Γ U θ → θ.2 = β) ↔
      ∀ θ : (Fin L → ℝ) × ℝ, Admissible γ Γ U θ → θ.1 = α)

end WantedExt.Biology.InvalidInstrumentIdentificationWanted
