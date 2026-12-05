/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Berkson's finite hospital selection model

Consider a finite set of diagnoses that occur independently with incidences `p i ∈ (0, 1)`.
Let `t i ∈ [0, 1]` be the probability that diagnosis `i` does not trigger admission, with
independent triggers and a background non-admission factor `t₀ ∈ (0, 1]`. For any group
specified by the diagnoses other than `c`, with positive total admitted mass, the admitted
frequency of `c` is its population incidence if `t c = 1`. This extends Berkson's zero-rate
comparison to arbitrary finite diagnostic groups and allows background admission (`t₀ < 1`).

## References

* Joseph Berkson, *Limitations of the Application of Fourfold Table Analysis to Hospital Data*,
  Biometrics Bulletin 2 (1946), no. 3, pp. 47–53, “Comment” (the unnumbered zero-selective-rate
  comparison); reprinted in International Journal of Epidemiology 43 (2014), no. 2, pp. 511–515,
  https://doi.org/10.1093/ije/dyu022.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.BerksonFiniteSelection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The population probability `∏_{i ∈ S} p_i ∏_{i ∉ S} (1 - p_i)` that the set of diseases of a
person is exactly `S`. -/
def diseaseSetProb (p : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

/-- The admission probability `f_S = 1 - t₀ ∏_{i ∈ S} t_i` of a person whose set of diseases is
`S`. -/
def admissionProb (t₀ : ℝ) (t : ι → ℝ) (S : Finset ι) : ℝ :=
  1 - t₀ * ∏ i ∈ S, t i

/-- The hospital mass `P(diseases = S, admitted) = P(S) f_S`. -/
def hospitalMass (p : ι → ℝ) (t₀ : ℝ) (t : ι → ℝ) (S : Finset ι) : ℝ :=
  diseaseSetProb p S * admissionProb t₀ t S

/-- The frequency of disease `c` among admitted persons whose disease set satisfies `G`:
`∑_{S ∈ G, c ∈ S} P(S, admitted) / ∑_{S ∈ G} P(S, admitted)`. It is meaningful when the group has
positive admitted mass; if that mass is `0`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def hospitalFrequency (p : ι → ℝ) (t₀ : ℝ) (t : ι → ℝ) (G : Finset ι → Prop)
    [DecidablePred G] (c : ι) : ℝ :=
  (∑ S ∈ Finset.univ.filter (fun S => G S ∧ c ∈ S), hospitalMass p t₀ t S) /
    ∑ S ∈ Finset.univ.filter G, hospitalMass p t₀ t S

open Finset

-- Inserting `c` pairs each group member without it with one that has it.
private theorem sum_group_with (c : ι) (G : Finset ι → Prop) [DecidablePred G]
    (f : Finset ι → ℝ) :
    ∑ S ∈ univ.filter (fun S => G (S.erase c) ∧ c ∈ S), f S =
      ∑ S ∈ univ.filter (fun S => G S ∧ c ∉ S), f (insert c S) := by
  symm
  refine sum_nbij' (insert c) (·.erase c) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS
    obtain ⟨hG, hcS⟩ := (mem_filter.mp hS).2
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [erase_insert hcS] using hG,
      mem_insert_self _ _⟩
  · intro T hT
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2.1, notMem_erase _ _⟩
  · intro S hS
    exact erase_insert (mem_filter.mp hS).2.2
  · intro T hT
    exact insert_erase (mem_filter.mp hT).2.2

private theorem sum_group (c : ι) (G : Finset ι → Prop) [DecidablePred G]
    (f : Finset ι → ℝ) :
    ∑ S ∈ univ.filter (fun S => G (S.erase c)), f S =
      ∑ S ∈ univ.filter (fun S => G S ∧ c ∉ S), (f (insert c S) + f S) := by
  have hfilter : (univ.filter (fun S => G (S.erase c))).filter (fun S => c ∉ S) =
      univ.filter (fun S => G S ∧ c ∉ S) := by
    ext S
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr_left (fun hcS => by rw [erase_eq_of_notMem hcS])
  rw [sum_add_distrib, ← sum_group_with, ← filter_filter, ← hfilter,
    sum_filter_add_sum_filter_not]

-- Pull out the population factor for `c` from each of the two paired masses.
private theorem hospitalMass_pair (p t : ι → ℝ) (t₀ : ℝ) {c : ι} {S : Finset ι}
    (hcS : c ∉ S) :
    let w := (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase c, (1 - p i)
    let u := t₀ * ∏ i ∈ S, t i
    hospitalMass p t₀ t (insert c S) = p c * w * (1 - t c * u) ∧
      hospitalMass p t₀ t S = (1 - p c) * w * (1 - u) := by
  have hcSc : c ∈ Sᶜ := mem_compl.mpr hcS
  dsimp only
  constructor
  · rw [hospitalMass, diseaseSetProb, admissionProb, compl_insert, prod_insert hcS, prod_insert hcS]
    ring
  · rw [hospitalMass, diseaseSetProb, admissionProb,
      ← prod_erase_mul _ (fun i => 1 - p i) hcSc]
    ring

/-- **Pair formula for the admitted frequency.** For a group specified by the other diagnoses,
write `w S = (∏ i ∈ S, p i) * ∏ i ∉ S, i ≠ c, (1 - p i)` for the population probability that the
other diagnoses are exactly `S`. Write `u S = t₀ * ∏ i ∈ S, t i` for the probability of not being
admitted with exactly those diagnoses and without `c`, including the background factor `t₀`.
The admitted masses with and without `c` are
`p c * w S * (1 - t c * u S)` and `(1 - p c) * w S * (1 - u S)`, respectively. The frequency is
the sum of the first masses divided by the sum of both, over the qualifying sets without `c`.
The identity holds algebraically for all parameters, including when both denominators vanish. -/
theorem hospitalFrequency_eq_sum_erase (p t : ι → ℝ) (t₀ : ℝ) (c : ι)
    (G : Finset ι → Prop) [DecidablePred G] :
    let sets := univ.filter (fun S => G S ∧ c ∉ S)
    let w (S : Finset ι) := (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase c, (1 - p i)
    let u (S : Finset ι) := t₀ * ∏ i ∈ S, t i
    hospitalFrequency p t₀ t (fun S => G (S.erase c)) c =
      (∑ S ∈ sets, p c * w S * (1 - t c * u S)) /
        ∑ S ∈ sets, (p c * w S * (1 - t c * u S) + (1 - p c) * w S * (1 - u S)) := by
  dsimp only
  rw [hospitalFrequency, sum_group_with, sum_group]
  congr 1
  · exact sum_congr rfl (fun _ hS => (hospitalMass_pair p t t₀ (mem_filter.mp hS).2.2).1)
  · refine sum_congr rfl (fun _ hS => ?_)
    obtain ⟨hwith, hwithout⟩ := hospitalMass_pair p t t₀ (mem_filter.mp hS).2.2
    exact congrArg₂ (· + ·) hwith hwithout

/-- **A disease with selective rate zero is compared validly** (Berkson 1946). Under the
independent population disease law (`diseaseSetProb`), let the diseases occur independently with
incidences `p_i ∈ (0, 1)` and probabilities `t_i ∈ [0, 1]` of not triggering admission, let
`t₀ ∈ (0, 1]`, and let disease `c` have selective rate zero, `t_c = 1`. For a diagnostic group
given by a predicate `G` on the other diseases, `S ∈ group ↔ G (S.erase c)`, with positive
admitted mass, the frequency of `c` among admitted members of the group is its population
incidence `p_c`.

Source: Berkson (1946), comment on valid comparisons. -/
theorem hospitalFrequency_eq_of_rate_zero (p t : ι → ℝ) (t₀ : ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ 1) (c : ι) (hc : t c = 1) (G : Finset ι → Prop) [DecidablePred G]
    (hpos : 0 < ∑ S ∈ Finset.univ.filter (fun S => G (S.erase c)), hospitalMass p t₀ t S) :
    hospitalFrequency p t₀ t (fun S => G (S.erase c)) c = p c := by
  -- The probability bounds specify the model; the algebra needs only `hc` and `hpos`.
  have _modelBounds : (∀ i, 0 < p i ∧ p i < 1 ∧ 0 ≤ t i ∧ t i ≤ 1) ∧ 0 < t₀ ∧ t₀ ≤ 1 :=
    ⟨fun i => ⟨hp0 i, hp1 i, ht0 i, ht1 i⟩, ht₀, ht₀'⟩
  rw [hospitalFrequency, div_eq_iff hpos.ne', sum_group_with, sum_group, mul_sum]
  refine sum_congr rfl (fun _ hS => ?_)
  obtain ⟨hwith, hwithout⟩ := hospitalMass_pair p t t₀ (mem_filter.mp hS).2.2
  rw [hwith, hwithout, hc, one_mul]
  ring

end Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
