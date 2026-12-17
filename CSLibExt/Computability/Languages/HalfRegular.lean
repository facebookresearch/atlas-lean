/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.Regularity
public import CSLibExt.Computability.Languages.RegularPowerProfiles

/-!
# The half of a regular language

Jeff Erickson, *Models of Computation*, Lecture 4, “Nondeterministic Automata” (Spring 2018),
Lemma 4.5, pp. 14–15 (not read; unverified). Instead of guessing the halfway state as in the
source, we keep the same finite monoid recognizer and accept an element precisely when its square
was accepted.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- **Half of a language.** For a language $L$, its half consists of those words $w$ for
which $ww$ belongs to $L$.

Source: J. Erickson, [*Models of
Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf), Spring
2018 notes, last updated December 28, 2018, Lecture 4, Lemma 4.5, p. 14 (not read; unverified). -/
def half (L : Language α) : Language α := {w | w ++ w ∈ L}

@[simp] theorem mem_half {L : Language α} {w : List α} : w ∈ half L ↔ w ++ w ∈ L := Iff.rfl

/-- **Half as a power condition.** The half of $L$ is the set of words $w$ with $w^k\in L$ for
some $k\in\{2\}$, the case $N=\{2\}$ of `IsRegular.exists_power_mem`. -/
theorem half_eq_setOf_exists_power_mem (L : Language α) :
    half L = ({w : List α | ∃ k ∈ ({2} : Set ℕ), ((FreeMonoid.ofList w) ^ k).toList ∈ L} :
      Language α) := by
  ext w
  change w ++ w ∈ L ↔ ∃ k ∈ ({2} : Set ℕ), ((FreeMonoid.ofList w) ^ k).toList ∈ L
  simp [pow_two]

/-- **Recognizing words whose double lies in a language.** If a monoid morphism $φ$
recognizes $L$ with accepting set $P$, then $φ$ recognizes the half of $L$ with
accepting set $\{s : s^2 \in P\}$.

Source: derived here for any recognizing monoid by testing the square of the image of the word. No
finite monoid is required for this identity. -/
theorem Recognizes.half {M : Type*} [Monoid M] {L : Language α} {φ : FreeMonoid α →* M}
    {P : Set M} (h : Recognizes L φ P) : Recognizes (half L) φ {s | s * s ∈ P} := by
  intro w
  simpa only [mem_half, Set.mem_ofPred_eq, FreeMonoid.toList_mul, map_mul] using h (w * w)

/-- **The half of a regular language is regular.** If $L$ is regular, the language of
words $w$ satisfying $ww\in L$ is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Lemma 4.5, pp. 14–15 (not read; unverified),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lemma proves
regularity of the double-word preimage for a finite alphabet using a guessed halfway state. Here a
finite recognizing monoid gives the result for any alphabet.

This is also the case $N=\{2\}$ of `IsRegular.exists_power_mem`, via
`half_eq_setOf_exists_power_mem`. -/
theorem IsRegular.half {L : Language α} (hL : L.IsRegular) : (half L).IsRegular := by
  let _ := finite_syntacticMonoid_of_isRegular hL
  exact (isRegular_iff_finite_syntacticMonoid _).2
    (finite_syntacticMonoid_of_recognizer _ _ (recognizes_syntacticMorphism L).half)

end Cslib.Language
