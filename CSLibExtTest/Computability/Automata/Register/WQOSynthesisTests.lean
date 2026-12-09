/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.WQOSynthesis

public section

namespace Cslib.Automata.Register.WQOSynthesisTests

open Cslib.Nominal Cslib.Language

/-! ### A complementing pair of one-register automata over `(ℕ, =)` -/

/-- One state, one rule storing every input atom; accepting states `acc`. With `acc = univ` it
accepts every word, with `acc = ∅` none. -/
def storeAll (acc : Set Unit) : RegisterAutomaton (eqStructure ℕ) Unit Unit 1 where
  init := {()}
  accept := acc
  rules := {⟨(), (), .top, some 0, ()⟩}
  rules_finite := Set.finite_singleton _

theorem storeAll_reachable_nonempty (acc : Set Unit) (w : List (Unit × ℕ)) :
    ((storeAll acc).reachable w).Nonempty := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨Config.init (), (), rfl, .nil _⟩
  | append_singleton w p ih =>
    obtain ⟨c, hc⟩ := ih
    rw [RegisterAutomaton.reachable_append_singleton]
    exact ⟨⟨(), Config.update c.regs (some 0) p.2⟩, c, hc, ⟨(), (), .top, some 0, ()⟩, rfl,
      rfl, Subsingleton.elim _ _, rfl, ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩,
      rfl⟩

theorem storeAll_language_univ : (storeAll Set.univ).language = Set.univ := by
  ext w
  obtain ⟨c, hc⟩ := storeAll_reachable_nonempty Set.univ w
  exact ⟨fun _ => Set.mem_univ w, fun _ => ⟨c, hc, Set.mem_univ _⟩⟩

theorem storeAll_language_empty : (storeAll ∅).language = (Set.univ : Language (Unit × ℕ))ᶜ := by
  ext w
  exact ⟨fun ⟨_, _, h⟩ => absurd h (Set.notMem_empty _), fun h => absurd (Set.mem_univ w) h⟩

theorem storeAll_def (acc : Set Unit) (w : List (Unit × ℕ)) (hw : w ≠ []) :
    ∀ c ∈ (storeAll acc).reachable w, (c.regs 0).isSome := by
  obtain ⟨w', p, rfl⟩ := List.eq_nil_or_concat w |>.resolve_left hw
  rw [List.concat_eq_append, RegisterAutomaton.reachable_append_singleton]
  rintro c ⟨c₀, -, t, ht, -, -, -, -, hregs⟩
  change t = ⟨(), (), .top, some 0, ()⟩ at ht
  subst ht
  rw [hregs]
  simp [Config.update]

/-! ### Positive snapshot domination and certificates -/

example (u : List (Unit × ℕ)) : nerodeRel (Set.univ : Language (Unit × ℕ)) u u :=
  nerodeRel_of_reachable_subset storeAll_language_univ storeAll_language_empty subset_rfl
    subset_rfl

-- The full reachable sets are a certificate; it decides membership.
example : [((), (3 : ℕ)), ((), 5)] ∈ (Set.univ : Language (Unit × ℕ)) ↔
    ∃ c ∈ (storeAll Set.univ).reachable [((), 3), ((), 5)],
      c.state ∈ (storeAll Set.univ).accept :=
  (IsCertificate.reachable _ (storeAll ∅) _).mem_iff storeAll_language_univ
    storeAll_language_empty

-- Certificates propagate along a letter.
example : IsCertificate (storeAll Set.univ) (storeAll ∅) ([((), (3 : ℕ))] ++ [((), 5)])
    ((storeAll Set.univ).post ((storeAll Set.univ).reachable [((), 3)]) ((), 5))
    ((storeAll ∅).post ((storeAll ∅).reachable [((), 3)]) ((), 5)) :=
  (IsCertificate.reachable _ _ _).post _

/-! ### Bounded certificates from WQO -/

-- Over equality atoms (which admit WQO), every nonempty word has a bounded certificate.
example : ∃ K : ℕ, ∀ v : List (Unit × ℕ), v ≠ [] → ∃ u : List (Unit × ℕ), u ≠ [] ∧
    IsCertificate (storeAll Set.univ) (storeAll ∅) v
      ((storeAll Set.univ).reachable u) ((storeAll ∅).reachable u) ∧
    reachSize (storeAll Set.univ) (storeAll ∅) u ≤ K :=
  exists_bounded_certificate (admitsWQO_eqStructure ℕ) _ _ (storeAll_def _) (storeAll_def _)

-- From `1-NRA ∩ co-1-NRA` recognizability alone.
example {L : Language (Unit × ℕ)} (h₁ : IsOneNRARecognizable (eqStructure ℕ) L)
    (h₂ : IsOneNRARecognizable (eqStructure ℕ) Lᶜ) :
    ∃ (Q₁ Q₂ : Type) (_ : Finite Q₁) (_ : Finite Q₂)
      (A : RegisterAutomaton (eqStructure ℕ) Unit Q₁ 1)
      (B : RegisterAutomaton (eqStructure ℕ) Unit Q₂ 1) (K : ℕ), A.language = L ∧
      B.language = Lᶜ ∧ ∀ v : List (Unit × ℕ), v ≠ [] → ∃ u : List (Unit × ℕ), u ≠ [] ∧
        IsCertificate A B v (A.reachable u) (B.reachable u) ∧ reachSize A B u ≤ K :=
  exists_bounded_certificates_of_oneNra (admitsWQO_eqStructure ℕ) h₁ h₂

end Cslib.Automata.Register.WQOSynthesisTests

end
