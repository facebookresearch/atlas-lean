/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Group.Hom.Defs

/-!
# Homomorphism testing over finite abelian groups

Let `G, H` be finite abelian groups and `f : G → H`. The homomorphism test draws `x, y`
independently and uniformly from `G` and rejects when `f x + f y ≠ f (x + y)`; write `ε` for
its rejection probability (`additivityDefect`). For each `x`, the values `f (x + y) - f y` as
`y` ranges over `G` are the votes for `x`, and `g x` (`pluralityCorrection`) is a value of
maximal vote frequency. Write `δ` for the minimum over homomorphisms `φ` of the fraction of
inputs where `f` and `φ` disagree.

Then: (1) every `g x` has frequency at least `1 - 2ε`; (2) if `ε < 1/6` then `g` is a
homomorphism disagreeing with `f` on at most a `2ε` fraction of inputs; (3) unconditionally
`ε ≥ min(1/6, δ/2)`. This generalizes the Blum–Luby–Rubinfeld linearity test
(`BooleanCube.blr_test`) from `𝔽₂ⁿ` to arbitrary finite abelian groups, replacing Fourier
analysis by plurality decoding.

## Main definitions

* `additivityDefect`: the rejection probability `ε` of the homomorphism test.
* `disagreeProb`: the fraction of inputs where two functions differ.
* `pluralityFreq`: the frequency of a value among the votes for `x`.
* `pluralityCorrection`: a choice of plurality value `g x` for each `x`.

## Main result

* `homomorphism_test`: plurality frequency bound, correction below `1/6`, and the
  unconditional `ε ≥ min(1/6, δ/2)` bound.

## References

* M. Blum, M. Luby and R. Rubinfeld, "Self-Testing/Correcting with Applications to Numerical
  Problems", Journal of Computer and System Sciences 47(3), 1993.
* O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge University
  Press, 2008.
-/

@[expose] public section

namespace MathlibExt.Complexity.HomomorphismTest

/-- **Additivity defect.** For `f : G → H` between finite abelian groups, the fraction of
pairs `(x, y)` with `f x + f y ≠ f (x + y)`: the rejection probability `ε` of the
homomorphism test for uniform independent `x, y`. -/
noncomputable def additivityDefect {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [DecidableEq H] (f : G → H) : ℝ :=
  ((Finset.univ.filter (fun p : G × G => f p.1 + f p.2 ≠ f (p.1 + p.2))).card : ℝ)
    / (Fintype.card (G × G) : ℝ)

/-- **Disagreement probability.** For `f g : G → H` with `G` finite, the fraction of inputs
`x` with `f x ≠ g x`. -/
noncomputable def disagreeProb {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [DecidableEq H] (f g : G → H) : ℝ :=
  ((Finset.univ.filter (fun x => f x ≠ g x)).card : ℝ) / (Fintype.card G : ℝ)

/-- **Plurality frequency.** For `f : G → H` between finite abelian groups, `x : G` and
`v : H`, the fraction of `y` whose vote `f (x + y) - f y` equals `v`. -/
noncomputable def pluralityFreq {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [DecidableEq H] (f : G → H) (x : G) (v : H) : ℝ :=
  ((Finset.univ.filter (fun y => f (x + y) - f y = v)).card : ℝ) / (Fintype.card G : ℝ)

/-- **Plurality correction.** For `f : G → H` between finite abelian groups, a choice of
value `g x` of maximal vote frequency for each `x : G`. -/
noncomputable def pluralityCorrection {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (f : G → H) (x : G) : H :=
  Classical.choose (Finset.exists_max_image Finset.univ (pluralityFreq f x) Finset.univ_nonempty)

/-- **Homomorphism testing over finite abelian groups.** Let `G, H` be finite abelian groups
and `f : G → H`, with `ε` the rejection probability of the homomorphism test
(`additivityDefect`) and `g` the plurality correction (`pluralityCorrection`). Then
(1) every `g x` has vote frequency at least `1 - 2ε`; (2) if `ε < 1/6` then `g` is a
homomorphism and disagrees with `f` on at most a `2ε` fraction of inputs; (3) some
homomorphism `φ` satisfies `min (1/6) (dist / 2) ≤ ε`, i.e. `ε ≥ min (1/6) (δ/2)` for `δ`
the minimum distance of `f` to a homomorphism.

`DecidableEq H` is a formalization hypothesis only; equality on a finite type is always
decidable.

Sources: M. Blum, M. Luby and R. Rubinfeld, "Self-Testing/Correcting with Applications to
Numerical Problems", Journal of Computer and System Sciences 47(3), 1993; O. Goldreich,
"Computational Complexity: A Conceptual Perspective", Cambridge University Press, 2008
(Exercise 9.21). -/
theorem_wanted homomorphism_test {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (f : G → H) :
    (∀ x, 1 - 2 * additivityDefect f ≤ pluralityFreq f x (pluralityCorrection f x))
      ∧ (additivityDefect f < 1 / 6 →
          (∃ φ : G →+ H, ∀ x, φ x = pluralityCorrection f x)
            ∧ disagreeProb f (pluralityCorrection f) ≤ 2 * additivityDefect f)
      ∧ ∃ φ : G →+ H, min (1 / 6) (disagreeProb f ⇑φ / 2) ≤ additivityDefect f

end MathlibExt.Complexity.HomomorphismTest
