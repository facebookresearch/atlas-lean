/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.NonClosure
public import Cslib.Computability.Languages.RegularLanguage
import CSLibExt.Computability.Languages.Finite
import Cslib.Computability.Languages.MyhillNerode
import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Kleene stars over unary and binary alphabets

Over an alphabet with at most one letter, the Kleene star of every language is regular.
Over two letters, the language of words $0^n1^n$ has a nonregular Kleene star.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, “Finite-State Machines”,
Exercise 2(a,b), p. 22 (PDF p. 57),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercises ask for the one-letter result and the existence of a binary counterexample.
-/

public section

open scoped Computability

namespace Cslib.Language

private def kstarLengths {α : Type*} (L : Language α) : AddSubmonoid ℕ where
  carrier := List.length '' (L∗ : Language α)
  zero_mem' := ⟨[], Language.nil_mem_kstar L, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u ++ v, (kstar_mul_kstar L).le (Language.append_mem_mul hu hv), List.length_append⟩

/-- **Unary Kleene stars are regular.** Over an alphabet with at most one letter, the Kleene
star of any language is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, “Finite-State Machines”,
Exercise 2(a), p. 22 (PDF p. 57),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for the one-letter case. -/
theorem isRegular_kstar_of_subsingleton {α : Type*} [Subsingleton α] (L : Language α) :
    (L∗).IsRegular := by
  -- Each generator length picks out a unique word.
  obtain ⟨s, hfin, hs⟩ :=
    AddSubmonoid.isAddFG_iff_finite.mp (Nat.addSubmonoid_fg (kstarLengths L))
  let G : Language α := List.length ⁻¹' s
  have hgen : s ⊆ kstarLengths L := hs ▸ AddSubmonoid.subset_closure
  have hGL : G ≤ L∗ := by
    intro w hw
    obtain ⟨v, hv, hlen⟩ := hgen hw
    exact List.length_injective hlen ▸ hv
  have hlen : kstarLengths L ≤ kstarLengths G := by
    rw [← hs, AddSubmonoid.closure_le]
    intro n hn
    obtain ⟨w, _, rfl⟩ := hgen hn
    exact ⟨w, (le_kstar : G ≤ G∗) hn, rfl⟩
  have hLG : L∗ ≤ G∗ := by
    intro w hw
    obtain ⟨v, hv, heq⟩ := hlen (show w.length ∈ kstarLengths L from ⟨w, hw, rfl⟩)
    exact List.length_injective heq ▸ hv
  rw [le_antisymm hLG ((kstar_mono hGL).trans (kstar_idem L).le)]
  exact IsRegular.kstar (IsRegular.of_finite (hfin.preimage List.length_injective.injOn))

/-- **A nonregular binary Kleene star.** Over the binary alphabet, the Kleene star of the
language of words $0^n1^n$ is not regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, “Finite-State Machines”,
Exercise 2(b), p. 22 (PDF p. 57),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for existence, without specifying the witness. -/
theorem not_isRegular_kstar_eqPowLang : ¬ ((eqPowLang false true)∗).IsRegular := by
  let L := eqPowLang false true
  let B : Language Bool := {w | w.count false = w.count true}
  have hbal : L∗ ≤ B := by
    apply kstar_le_of_mul_le_left
    · intro w hw
      obtain rfl := (Language.mem_one _).mp hw
      rfl
    · rintro _ ⟨x, hx, _, ⟨n, rfl⟩, rfl⟩
      change x.count false = x.count true at hx
      simp [B, List.count_replicate, hx]
  -- Appending i ones distinguishes the prefix of i zeros from any other all-zero prefix.
  intro hreg
  have : Finite (L∗).NerodeQuotient := Language.IsRegular.finite_nerodeQuotient hreg
  obtain ⟨i, j, hne, hq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (Quotient.mk _ (List.replicate n false) : (L∗).NerodeQuotient))
  have hmem : List.replicate i false ++ List.replicate i true ∈ L∗ :=
    (le_kstar : L ≤ L∗) ⟨i, rfl⟩
  have h := hbal (((Quotient.exact hq) (List.replicate i true)).mp hmem)
  exact hne (by simpa [B, List.count_replicate] using h.symm)

end Cslib.Language
