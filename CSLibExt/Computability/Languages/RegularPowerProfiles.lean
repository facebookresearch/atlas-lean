/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.Regularity

/-!
# Recognizing conditions on the powers of a word

If a finite monoid recognizes `L`, the image of a single word determines which of its powers
lie in `L`. Changing the accepting set of the same recognizer therefore suffices, even when
the condition imposed on the set of exponents is not decidable.
-/

@[expose] public section

namespace Cslib.Language

/-- **Regularity for conditions on word powers.** Let $L$ be a regular language and let
$\mathcal F$ be any family of subsets of the natural numbers. The words $w$ for which
$\{k\ge 0:w^k\in L\}$ belongs to $\mathcal F$ form a regular language. The zeroth power
of a word is the empty word. There is no effectiveness assumption on $\mathcal F$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 10(a–f), pp. 20–21,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity for six particular conditions on the exponents over a finite alphabet. Quantification
over an arbitrary family of exponent profiles and arbitrary alphabet is proved here. -/
theorem IsRegular.power_profile {α : Type*} {L : Language α} (h : L.IsRegular)
    (F : Set (Set ℕ)) :
    Language.IsRegular {w : List α | {k : ℕ | ((FreeMonoid.ofList w) ^ k).toList ∈ L} ∈ F} := by
  let φ := syntacticMorphism L
  let P := syntacticAccept L
  have hr : Recognizes L φ P := recognizes_syntacticMorphism L
  let _ := finite_syntacticMonoid_of_isRegular h
  apply (isRegular_iff_finite_syntacticMonoid _).2
  apply finite_syntacticMonoid_of_recognizer φ {s | {k : ℕ | s ^ k ∈ P} ∈ F}
  intro x
  change ({k : ℕ | (FreeMonoid.ofList x.toList ^ k).toList ∈ L} ∈ F) ↔
    {k : ℕ | φ x ^ k ∈ P} ∈ F
  simp only [FreeMonoid.ofList_toList]
  have he : {k : ℕ | (x ^ k).toList ∈ L} = {k : ℕ | φ x ^ k ∈ P} := by
    ext k
    simpa only [Set.mem_ofPred_eq, map_pow] using hr (x ^ k)
  rw [he]

/-- **Regular languages admit arbitrary sets of root exponents.** For a regular language $L$
and a fixed set $N$ of nonnegative integers, the language of words $w$ for which $w^k\in L$
for at least one $k\in N$ is regular. The set $N$ need not be finite or computable.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 10(f), p. 21,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for a
regular root language for every fixed set of nonnegative exponents and explicitly does not require
an effective automaton construction. The arbitrary-alphabet proof is given here. -/
theorem IsRegular.exists_power_mem {α : Type*} {L : Language α} (h : L.IsRegular) (N : Set ℕ) :
    Language.IsRegular {w : List α | ∃ k ∈ N, ((FreeMonoid.ofList w) ^ k).toList ∈ L} :=
  IsRegular.power_profile h {S | ∃ k ∈ N, k ∈ S}

end Cslib.Language
