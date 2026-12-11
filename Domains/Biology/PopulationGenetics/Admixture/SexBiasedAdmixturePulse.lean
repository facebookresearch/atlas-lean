/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Classical.XLinked

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sex-biased single-pulse admixture: X-chromosomal and autosomal ancestry

Expected ancestry from one source after a single admixture pulse with
possibly different female and male founding contributions.

From generation `1` on, autosomal ancestry is the mean of the founding
fractions in both sexes. X-chromosomal ancestry follows X-linked transmission:
the female deviation from the weighted mean `H̄_X` decays as `(-1/2)^t`, each
generation's males equal the previous generation's females, and both sexes
converge to `H̄_X`. The sex-specific founding contributions are recovered as
`s_f = 3 * H̄_X - 2 * H_A` and `s_m = 4 * H_A - 3 * H̄_X`, so `H̄_X > H_A` holds
exactly for a female-biased contribution.

## Main results

* `SexBiasedAdmixturePulseWanted.sexBiasedAdmixturePulse`: autosomal constancy
  from generation `1` on, the X-chromosomal closed form and male-female shift,
  convergence of both sexes, the inversion formulas, and the comparison
  `H̄_X > H_A ↔ s_f > s_m`.

## References

* S. J. Micheletti, K. Bryc, S. G. Ancona Esselmann et al., "Genetic consequences
  of the transatlantic slave trade in the Americas", American Journal of Human Genetics
  (2020), Material and Methods (sex-bias analysis) and Table 1,
  https://doi.org/10.1016/j.ajhg.2020.06.012.
* A. Goldberg and N. A. Rosenberg, "Beyond 2/3 and 1/3: the complex signatures of
  sex-biased admixture on the X chromosome", Genetics 201 (2015), 263–279,
  https://doi.org/10.1534/genetics.115.178509.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.SexBiasedAdmixturePulseWanted

open MathlibExt.Biology.PopulationGenetics.Classical

/-- One generation of autosomal transmission: every offspring takes the mean of a random
mother's and a random father's expected ancestry, so both sexes agree from generation `1`
on. `x.1` is the female value, `x.2` the male value. -/
noncomputable def autosomalStep (x : ℝ × ℝ) : ℝ × ℝ :=
  ((x.1 + x.2) / 2, (x.1 + x.2) / 2)

/-- Expected autosomal ancestry pair `(female, male)` in generation `t`, evolving by
`autosomalStep` from the founding fractions `(s_f, s_m)`. -/
noncomputable def autosomalPair (s_f s_m : ℝ) (t : ℕ) : ℝ × ℝ :=
  autosomalStep^[t] (s_f, s_m)

/-- Expected autosomal ancestry from the source `S` of an individual in generation `t`: the female
entry of the autosomal ancestry pair obtained from the founding fractions `(s_f, s_m)` by `t`
autosomal steps. -/
noncomputable def autosomalAncestry (s_f s_m : ℝ) (t : ℕ) : ℝ :=
  (autosomalPair s_f s_m t).1

/-- Expected X-chromosomal ancestry pair `(female, male)` in generation `t`, evolving by
X-linked transmission from the founding fractions `(s_f, s_m)`. -/
noncomputable def xAncestry (s_f s_m : ℝ) (t : ℕ) : ℝ × ℝ :=
  XLinked.step^[t] (s_f, s_m)

/-- Expected X-chromosomal ancestry from the source `S` of a female in generation `t`: the female
entry of the X-chromosomal ancestry pair obtained from the founding fractions `(s_f, s_m)` by
`t` generations of X-linked transmission. -/
noncomputable def xFemaleAncestry (s_f s_m : ℝ) (t : ℕ) : ℝ :=
  (xAncestry s_f s_m t).1

/-- Expected X-chromosomal ancestry from the source `S` of a male in generation `t`: the male entry
of the X-chromosomal ancestry pair obtained from the founding fractions `(s_f, s_m)` by `t`
generations of X-linked transmission. -/
noncomputable def xMaleAncestry (s_f s_m : ℝ) (t : ℕ) : ℝ :=
  (xAncestry s_f s_m t).2

@[simp] private theorem autosomalStep_fst (x : ℝ × ℝ) :
    (autosomalStep x).1 = (x.1 + x.2) / 2 := rfl
@[simp] private theorem autosomalStep_snd (x : ℝ × ℝ) :
    (autosomalStep x).2 = (x.1 + x.2) / 2 := rfl

/-- Every positive iterate of `autosomalStep` from the founding fractions is the constant
pair of founding means: one step already replaces both entries by the mean. -/
private theorem autosomalStep_iterate_succ (s_f s_m : ℝ) (n : ℕ) :
    autosomalStep^[n + 1] (s_f, s_m) = ((s_f + s_m) / 2, (s_f + s_m) / 2) := by
  induction n with
  | zero => rw [Function.iterate_succ_apply']; simp [autosomalStep]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Prod.ext_iff]
      constructor <;> simp [autosomalStep]

/-- Autosomal ancestry from generation `1` on is the mean of the founding fractions. -/
private theorem autosomalAncestry_of_pos (s_f s_m : ℝ) (t : ℕ) (ht : 1 ≤ t) :
    autosomalAncestry s_f s_m t = (s_f + s_m) / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : t ≠ 0)
  have h := autosomalStep_iterate_succ s_f s_m n
  rw [autosomalAncestry, autosomalPair, h]

/-- The male entry of the autosomal pair from generation `1` on is the mean of the
founding fractions. -/
private theorem autosomalPair_snd_of_pos (s_f s_m : ℝ) (t : ℕ) (ht : 1 ≤ t) :
    (autosomalPair s_f s_m t).2 = (s_f + s_m) / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : t ≠ 0)
  have h := autosomalStep_iterate_succ s_f s_m n
  rw [autosomalPair, h]

/-- **Sex-biased single-pulse admixture: X-chromosomal and autosomal ancestry.**

An admixed population is founded in generation `0` by one admixture event: among the
founding females a fraction `s_f` derive from a source `S`, among the founding males a
fraction `s_m`; afterwards there is no further input, mating is random, and generations are
discrete with no selection or drift in the expected values.

Autosomal ancestry starts from the founding pair `(s_f, s_m)` and evolves by
`autosomalStep` (each offspring takes the mean of a random mother and a random father);
from generation `1` on, both sexes have ancestry `(s_f + s_m) / 2`.

X-chromosomal ancestry evolves by X-linked transmission
(`XLinked.step x = ((x.1 + x.2) / 2, x.1)`: daughters receive one X from each parent,
sons receive their X from the mother), so the female deviation from
`H̄_X = XLinked.pbar (s_f, s_m) = (2 * s_f + s_m) / 3` decays as `(-1/2)^t`, each
generation's males equal the previous generation's females, and both sexes converge to
`H̄_X`, with damped oscillation when `s_f ≠ s_m` (both constant when `s_f = s_m`).

In the long run the sex-specific contributions are recovered as
`s_f = 3 H̄_X - 2 H_A` and `s_m = 4 H_A - 3 H̄_X`, so `H̄_X > H_A` iff `s_f > s_m`:
X-chromosomal ancestry exceeding autosomal ancestry signals a female-biased contribution
from that source.

Sources: S. J. Micheletti, K. Bryc, S. G. Ancona Esselmann et al., "Genetic consequences
of the transatlantic slave trade in the Americas", American Journal of Human Genetics
(2020), Material and Methods (sex-bias analysis) and Table 1,
https://doi.org/10.1016/j.ajhg.2020.06.012; A. Goldberg and N. A. Rosenberg, "Beyond 2/3
and 1/3: the complex signatures of sex-biased admixture on the X chromosome", Genetics 201
(2015), 263–279, https://doi.org/10.1534/genetics.115.178509. -/
public theorem sexBiasedAdmixturePulse (s_f s_m : ℝ) :
    (XLinked.pbar (s_f, s_m) = (2 * s_f + s_m) / 3)
      ∧ (autosomalPair s_f s_m 0).1 = s_f
      ∧ (autosomalPair s_f s_m 0).2 = s_m
      ∧ (∀ t : ℕ, 1 ≤ t → autosomalAncestry s_f s_m t = (s_f + s_m) / 2
          ∧ (autosomalPair s_f s_m t).2 = (s_f + s_m) / 2)
      ∧ xFemaleAncestry s_f s_m 0 = s_f
      ∧ xMaleAncestry s_f s_m 0 = s_m
      ∧ (∀ t : ℕ, xFemaleAncestry s_f s_m t - XLinked.pbar (s_f, s_m) =
          (-1 / 2 : ℝ) ^ t * (s_f - XLinked.pbar (s_f, s_m)))
      ∧ (∀ t : ℕ, xMaleAncestry s_f s_m (t + 1) = xFemaleAncestry s_f s_m t)
      ∧ Tendsto (fun t : ℕ => xFemaleAncestry s_f s_m t) atTop
          (𝓝 (XLinked.pbar (s_f, s_m)))
      ∧ Tendsto (fun t : ℕ => xMaleAncestry s_f s_m t) atTop
          (𝓝 (XLinked.pbar (s_f, s_m)))
      ∧ (∀ t : ℕ, 1 ≤ t →
          s_f = 3 * XLinked.pbar (s_f, s_m) - 2 * autosomalAncestry s_f s_m t)
      ∧ (∀ t : ℕ, 1 ≤ t →
          s_m = 4 * autosomalAncestry s_f s_m t - 3 * XLinked.pbar (s_f, s_m))
      ∧ (∀ t : ℕ, 1 ≤ t →
          (XLinked.pbar (s_f, s_m) > autosomalAncestry s_f s_m t ↔ s_f > s_m))
    := by
  have hpbar : XLinked.pbar (s_f, s_m) = (2 * s_f + s_m) / 3 := rfl
  refine ⟨hpbar, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨autosomalAncestry_of_pos s_f s_m t ht, autosomalPair_snd_of_pos s_f s_m t ht⟩
  · intro t
    exact XLinked.fst_iterate_sub_pbar (s_f, s_m) t
  · intro t
    simp only [xMaleAncestry, xFemaleAncestry, xAncestry, Function.iterate_succ_apply',
      XLinked.step_snd]
  · exact XLinked.tendsto_fst_iterate (s_f, s_m)
  · exact XLinked.tendsto_snd_iterate (s_f, s_m)
  · intro t ht
    rw [autosomalAncestry_of_pos s_f s_m t ht, hpbar]
    ring
  · intro t ht
    rw [autosomalAncestry_of_pos s_f s_m t ht, hpbar]
    ring
  · intro t ht
    rw [hpbar, autosomalAncestry_of_pos s_f s_m t ht]
    constructor <;> intro h <;> linarith

end WantedExt.Biology.SexBiasedAdmixturePulseWanted
