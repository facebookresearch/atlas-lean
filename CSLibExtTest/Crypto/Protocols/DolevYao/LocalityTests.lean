/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Protocols.DolevYao.Locality

/-!
# Dolev-Yao locality and completeness tests

Checks for completeness, the locality lemma and the `Decidable` instance: the saturation tests'
knowledge sets decided through the instance, positive and negative; non-deducibility obtained from
a rejected run through completeness; a composed goal whose derivations pass through a pair outside
`st(S)` but inside `st(S ∪ {t})`; a derivation through a pair outside `st(S ∪ {t})` that
completeness still turns into an accepted run and locality into a derivation inside
`st(S ∪ {t})`; agreement with the closure-based non-deducibility examples of the deduction tests;
and axiom reports for the main theorems.
-/

set_option autoImplicit false

namespace Cslib.Crypto.Protocols.DolevYao.LocalityTests

/-- The saturation tests' knowledge whose secret `s` is first reached in the fourth round. -/
def chainKnowledge : Finset (Msg String) :=
  {Msg.pair (Msg.atom "k1") (Msg.senc (Msg.atom "k2") (Msg.atom "k1")),
    Msg.senc (Msg.atom "s") (Msg.pair (Msg.atom "k1") (Msg.atom "k2"))}

/-- The same knowledge with the key `⟨k1, k3⟩`, whose atom `k3` is never learned. -/
def lockedKnowledge : Finset (Msg String) :=
  {Msg.pair (Msg.atom "k1") (Msg.senc (Msg.atom "k2") (Msg.atom "k1")),
    Msg.senc (Msg.atom "s") (Msg.pair (Msg.atom "k1") (Msg.atom "k3"))}

/-- A secret under the public key of `k`, together with the private key `k`. -/
def asymKnowledge : Finset (Msg String) :=
  {Msg.aenc (Msg.atom "s") (Msg.pk (Msg.atom "k")), Msg.atom "k"}

/-! ### The instance on the saturation tests' knowledge sets -/

example : Deducible (↑chainKnowledge : Set (Msg String)) (Msg.atom "s") := by
  decide +kernel

example : ¬ Deducible (↑lockedKnowledge : Set (Msg String)) (Msg.atom "s") := by
  decide +kernel

/-- A pair with an underivable component is not deducible either. -/
example : ¬ Deducible (↑lockedKnowledge : Set (Msg String))
    (Msg.pair (Msg.atom "k2") (Msg.atom "s")) := by
  decide +kernel

/-- A public key does not decrypt. -/
example : ¬ Deducible
    (↑({Msg.aenc (Msg.atom "s") (Msg.pk (Msg.atom "k")), Msg.pk (Msg.atom "k")} :
      Finset (Msg String)) : Set (Msg String)) (Msg.atom "s") := by
  decide +kernel

example : Deducible (↑asymKnowledge : Set (Msg String)) (Msg.atom "s") := by
  decide +kernel

example : Deducible (↑asymKnowledge : Set (Msg String))
    (Msg.pair (Msg.atom "s") (Msg.atom "k")) := by
  decide +kernel

example : ¬ Deducible (↑(∅ : Finset (Msg String)) : Set (Msg String)) (Msg.atom "a") := by
  decide +kernel

example : Deducible (↑({Msg.atom "a"} : Finset (Msg String)) : Set (Msg String))
    (Msg.atom "a") := by
  decide +kernel

/-! ### Non-deducibility through completeness -/

/-- The rejected run of the saturation tests becomes non-deducibility: a derivation would make the
procedure accept. -/
example : ¬ Deducible (↑lockedKnowledge : Set (Msg String)) (Msg.atom "s") := fun h =>
  absurd (isDeducible_of_deducible h) (by decide +kernel)

/-- The same through the saturation: `s` is not in the fixed point. -/
example : ¬ Deducible (↑lockedKnowledge : Set (Msg String)) (Msg.atom "s") := fun h =>
  absurd (mem_saturation_of_deducible h) (by decide +kernel)

/-! ### A composed goal: derivations leave `st(S)` but stay in `st(S ∪ {t})` -/

/-- The goal `senc ⟨s, k⟩ k`: every derivation from `asymKnowledge` builds the pair `⟨s, k⟩`. -/
def composedGoal : Msg String :=
  Msg.senc (Msg.pair (Msg.atom "s") (Msg.atom "k")) (Msg.atom "k")

example : Msg.pair (Msg.atom "s") (Msg.atom "k") ∉ subtermSet asymKnowledge ∧
    Msg.pair (Msg.atom "s") (Msg.atom "k") ∈ subtermSet (insert composedGoal asymKnowledge) := by
  decide

example : isDeducible asymKnowledge composedGoal = true := by
  decide +kernel

/-- No derivation stays inside `st(S)`: the goal itself lies outside. -/
example : ¬ DeducibleWithin (↑(subtermSet asymKnowledge) : Set (Msg String))
    (↑asymKnowledge : Set (Msg String)) composedGoal := fun h =>
  absurd (Finset.mem_coe.mp h.conclusion_mem) (by decide)

/-- Locality gives a derivation inside `st(S ∪ {t})`. -/
example : DeducibleWithin (↑(subtermSet (insert composedGoal asymKnowledge)) : Set (Msg String))
    (↑asymKnowledge : Set (Msg String)) composedGoal :=
  (deducible_iff_deducibleWithin asymKnowledge composedGoal).mp
    (deducible_of_isDeducible (by decide +kernel))

/-! ### A derivation that leaves `st(S ∪ {t})` -/

/-- A symmetric ciphertext of `s` with its key `k`. -/
def symKnowledge : Finset (Msg String) :=
  {Msg.senc (Msg.atom "s") (Msg.atom "k"), Msg.atom "k"}

/-- The pair `⟨k, k⟩` is no subterm of the knowledge or of the goal `s`. -/
example : Msg.pair (Msg.atom "k") (Msg.atom "k") ∉
    subtermSet (insert (Msg.atom "s") symKnowledge) := by
  decide

/-- A derivation of `s` that composes `⟨k, k⟩` and projects the key back before decrypting. -/
theorem detour : Deducible (↑symKnowledge : Set (Msg String)) (Msg.atom "s") :=
  have hc : Msg.senc (Msg.atom "s") (Msg.atom "k") ∈ (↑symKnowledge : Set (Msg String)) :=
    Finset.mem_coe.mpr (by decide)
  have hk : Msg.atom "k" ∈ (↑symKnowledge : Set (Msg String)) := Finset.mem_coe.mpr (by decide)
  Deducible.sdec (Deducible.mem hc)
    (Deducible.fst (Deducible.pair (Deducible.mem hk) (Deducible.mem hk)))

/-- Completeness decides the goal from that derivation, with no evaluation. -/
example : isDeducible symKnowledge (Msg.atom "s") = true :=
  isDeducible_of_deducible detour

/-- Locality turns it into a derivation inside `st(S ∪ {t})`. -/
example : DeducibleWithin (↑(subtermSet (insert (Msg.atom "s") symKnowledge)) : Set (Msg String))
    (↑symKnowledge : Set (Msg String)) (Msg.atom "s") :=
  (deducible_iff_deducibleWithin symKnowledge (Msg.atom "s")).mp detour

/-! ### Agreement with the closure-based examples of the deduction tests -/

example : ¬ Deducible (↑({Msg.atom "a"} : Finset (Msg String)) : Set (Msg String))
    (Msg.atom "b") := by
  decide +kernel

example : ¬ Deducible (↑({Msg.atom "k"} : Finset (Msg String)) : Set (Msg String))
    (Msg.pk (Msg.atom "k")) := by
  decide +kernel

/-! ### Universal checks -/

/-- With no bound on the labels, deduction within the bound is deduction. -/
theorem deducibleWithin_univ_iff {A : Type} (S : Set (Msg A)) (t : Msg A) :
    DeducibleWithin Set.univ S t ↔ Deducible S t := by
  constructor
  · exact DeducibleWithin.deducible
  · intro h
    induction h with
    | mem hm => exact DeducibleWithin.mem hm (Set.mem_univ _)
    | pair _ _ ih1 ih2 => exact DeducibleWithin.pair ih1 ih2 (Set.mem_univ _)
    | fst _ ih => exact DeducibleWithin.fst ih (Set.mem_univ _)
    | snd _ ih => exact DeducibleWithin.snd ih (Set.mem_univ _)
    | senc _ _ ih1 ih2 => exact DeducibleWithin.senc ih1 ih2 (Set.mem_univ _)
    | sdec _ _ ih1 ih2 => exact DeducibleWithin.sdec ih1 ih2 (Set.mem_univ _)
    | aenc _ _ ih1 ih2 => exact DeducibleWithin.aenc ih1 ih2 (Set.mem_univ _)
    | adec _ _ ih1 ih2 => exact DeducibleWithin.adec ih1 ih2 (Set.mem_univ _)

/-- The instance agrees with the procedure. -/
theorem decide_deducible_eq_isDeducible {A : Type} [DecidableEq A] (S : Finset (Msg A))
    (t : Msg A) : decide (Deducible (↑S : Set (Msg A)) t) = isDeducible S t := by
  cases h : isDeducible S t
  · apply decide_eq_false
    intro d
    have ht := (isDeducible_iff S t).mpr d
    rw [h] at ht
    exact Bool.noConfusion ht
  · apply decide_eq_true
    exact (isDeducible_iff S t).mp h

/-- A rejected run means non-deducibility. -/
theorem not_deducible_iff_isDeducible_eq_false {A : Type} [DecidableEq A] (S : Finset (Msg A))
    (t : Msg A) : ¬ Deducible (↑S : Set (Msg A)) t ↔ isDeducible S t = false := by
  rw [← isDeducible_iff S t, Bool.not_eq_true]

/-- Nothing is deducible from the empty knowledge set. -/
theorem not_deducible_empty {A : Type} [DecidableEq A] (t : Msg A) :
    ¬ Deducible (↑(∅ : Finset (Msg A)) : Set (Msg A)) t := by
  intro d
  have hC :=
    Deducible.of_subset_closure (S := (↑(∅ : Finset (Msg A)) : Set (Msg A)))
      (C := (∅ : Set (Msg A))) (m := t)
      (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) d
  simp at hC

#print axioms DeducibleWithin.deducible
#print axioms DeducibleWithin.conclusion_mem
#print axioms deducibleWithin_of_mem_saturation
#print axioms mem_saturation_of_deducible
#print axioms deducible_iff_deducibleWithin
#print axioms isDeducible_of_deducible
#print axioms isDeducible_iff
#print axioms Deducible.instDecidable

end Cslib.Crypto.Protocols.DolevYao.LocalityTests
