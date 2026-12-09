/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Linkage
public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Haldane inheritance and digital twin randomization
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped BigOperators NNReal ProbabilityTheory

namespace WantedExt.Biology.HaldaneDigitalTwin

/-- Sites, ordered separately on each chromosome. -/
abbrev Sites (c : ℕ) (p : Fin c → ℕ) := Σ chr : Fin c, Fin (p chr)

/-- Phased offspring alleles; the Boolean index selects maternal or paternal inheritance. -/
abbrev Haplotypes (n c : ℕ) (p : Fin c → ℕ) := Fin n → Bool → Sites c p → Bool

/-- The two maternal and two paternal parental haplotypes for each offspring. -/
abbrev Parents (n c : ℕ) (p : Fin c → ℕ) := Fin n → Bool → Bool → Sites c p → Bool

/-- Haldane's hidden-origin law, summed over origins, with independent mutation emissions.
The initial factor on each chromosome is `1 / 2`; a transition stays with probability
`1 - haldane d`. The products include both parental sides and all offspring. -/
noncomputable def haldaneMass (n c : ℕ) (p : Fin c → ℕ)
    (d : Sites c p → ℝ≥0) (ε : ℝ) (a : Parents n c p) (x : Haplotypes n c p) : ℝ := by
  classical
  exact ∑ u : Haplotypes n c p, ∏ i, ∏ side, ∏ j : Sites c p,
    (if j.2.val = 0 then (1 / 2 : ℝ)
      else if u i side j = u i side
        ⟨j.1, ⟨j.2.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2.isLt⟩⟩
      then 1 - haldane (d j) else haldane (d j)) *
    (if x i side j = a i side (u i side j) j then 1 - ε else ε)

/-- A canonical encoding of the retained alleles outside a group. -/
def outside (n c : ℕ) (p : Fin c → ℕ) (g : Finset (Sites c p))
    (x : Haplotypes n c p) : Haplotypes n c p :=
  fun i side j => if j ∈ g then false else x i side j

/-- The Haldane conditional mass given the retained alleles and parents.
It vanishes on incompatible alleles and on conditioning fibers of zero model mass. -/
noncomputable def conditionalMass (n c : ℕ) (p : Fin c → ℕ)
    (d : Sites c p → ℝ≥0) (ε : ℝ) (g : Finset (Sites c p))
    (a : Parents n c p) (b x : Haplotypes n c p) : ℝ := by
  classical
  exact if outside n c p g x = b then
    haldaneMass n c p d ε a x /
      (∑ z : Haplotypes n c p,
        if outside n c p g z = b then haldaneMass n c p d ε a z else 0)
    else 0

/-- The upper-tail Monte Carlo p-value, counting ties and the observed score. -/
noncomputable def digitalTwinPValue (K : ℕ) (observed : ℝ) (twins : Fin K → ℝ) : ℝ := by
  classical
  exact (1 + ((Finset.univ.filter fun k => observed ≤ twins k).card : ℝ)) /
    ((K : ℝ) + 1)

/-- The transmission disequilibrium statistic at one site. -/
noncomputable def transmissionScore (n c : ℕ) (p : Fin c → ℕ) (j : Sites c p)
    (x : Haplotypes n c p) (y : Fin n → ℝ) : ℝ := by
  classical
  exact ∑ i, ((x i true j).toNat + (x i false j).toNat : ℕ) *
    (if y i = 1 then (1 : ℝ) else 0)

/-- Under the local null, the Haldane digital twin test is valid in finite samples for
any measurable statistic. `μ` is the joint experiment, including all replacement randomness.
`h_haldane` specifies the conditional inheritance law; its hidden-path factorization gives
fair initial origins, the Markov transitions, independent mutation emissions, and independent
maternal and paternal inheritance conditional on the parents. `h_twins` specifies independent
conditional draws from that same law, independent of the observed alleles and phenotype.

On each finite fiber of `(X_{-g}, A)`, `h_null` is the local conditional-independence null:
the full `X` and `X_g` carry the same information there. An arbitrary site group includes any
block of a partition. The measurable phenotype space and ambient probability space are
unrestricted. Nonnegative map distances and `ε ∈ [0, 1]` express the probability parameters.
The parents `A`, the alleles `X`, the phenotype `Y` and each twin `twins k` are measurable.

The transmission disequilibrium test is the instance with `Φ = Fin n → ℝ`, `g` the whole
chromosome containing `j`, and `T x y = transmissionScore n c p j x y`. Its p-value is the
same finite-`K` digital twin output; exactness refers to finite-sample calibration.

Source: S. Bates, M. Sesia, C. Sabatti and E. Candès, “Causal inference in genetic trio
studies”, PNAS 117(39) (2020), 24117–24126, Eqs. 1–4, Algorithm 1, Proposition 1,
Theorem 1 and Methods (“The Haldane HMM”), https://doi.org/10.1073/pnas.2007743117. -/
theorem_wanted isValidPValue_haldaneDigitalTwin
    (n c K : ℕ) (p : Fin c → ℕ) (d : Sites c p → ℝ≥0)
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (g : Finset (Sites c p))
    {Ω Φ : Type*} [MeasurableSpace Ω] [MeasurableSpace Φ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Parents n c p) (X : Ω → Haplotypes n c p) (Y : Ω → Φ)
    (twins : Fin K → Ω → Haplotypes n c p)
    (hA : Measurable A) (hX : Measurable X) (hY : Measurable Y)
    (h_measurable_twins : ∀ k, Measurable (twins k))
    (h_haldane : ∀ (a : Parents n c p) (x : Haplotypes n c p),
      μ {ω | A ω = a ∧ X ω = x} =
        μ {ω | A ω = a} * ENNReal.ofReal (haldaneMass n c p d ε a x))
    (h_null : ∀ (a : Parents n c p) (b : Haplotypes n c p),
      IndepFun X Y (μ[|{ω | A ω = a ∧ outside n c p g (X ω) = b}]))
    (h_twins : ∀ (a : Parents n c p) (b x : Haplotypes n c p)
      (z : Fin K → Haplotypes n c p) (B : Set Φ), MeasurableSet B →
      μ {ω | A ω = a ∧ outside n c p g (X ω) = b ∧ X ω = x ∧ Y ω ∈ B ∧
        (fun k => twins k ω) = z} =
      μ {ω | A ω = a ∧ outside n c p g (X ω) = b ∧ X ω = x ∧ Y ω ∈ B} *
        ∏ k, ENNReal.ofReal (conditionalMass n c p d ε g a b (z k)))
    (T : Haplotypes n c p → Φ → ℝ) (hT : Measurable (Function.uncurry T)) :
    IsValidPValue μ (fun ω => digitalTwinPValue K (T (X ω) (Y ω))
      (fun k => T (twins k ω) (Y ω)))

end WantedExt.Biology.HaldaneDigitalTwin
