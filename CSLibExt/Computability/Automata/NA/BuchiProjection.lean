/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.NA.BuchiEmptiness
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Büchi automata are closed under projection

Let `π : A × {0,1}^(n+1) → A × {0,1}^n` delete the last component of a letter, with a vector
of `{0,1}^(n+1)` written as a Boolean tuple `Fin (n + 1) → Bool` and `π c = (c.1, Fin.init c.2)`,
and let it act on infinite words letter by letter (upstream CSLib's `Cslib.ωLanguage.map`).

* `Cslib.Automata.NA.Buchi.exists_buchi_projection`: for every type `A`, every `n` and every
  nondeterministic Büchi automaton `na` over `A × (Fin (n + 1) → Bool)` (upstream CSLib's
  `Cslib.Automata.NA.Buchi`, with any type of states and any set of start states), some
  nondeterministic Büchi automaton over `A × (Fin n → Bool)` with the same states, start states
  and accepting states as `na`, whose transitions from `s` to `t` reading `b` are exactly the
  transitions of `na` from `s` to `t` reading some letter `c` with `π c = b`, accepts exactly the
  image under `π` of the language of `na`.

In the translation of monadic second-order formulas over infinite words into Büchi automata,
where the extra components of the letters code sets of positions, this construction handles
existential quantification over the set that the last component codes.

## References

* W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik und
  Praktische Mathematik, Universität Kiel, May 1996 (preprint of the chapter in *Handbook of
  Formal Languages*, vol. 3, Springer, 1997): proof of Theorem 3.1, carried over to infinite
  words in the proof of Theorem 5.9.
-/

@[expose] public section

namespace Cslib.Automata.NA.Buchi

open ωAcceptor

/-- **Büchi automata are closed under projection.** Let
$\pi : A \times \{0,1\}^{n+1} \to A \times \{0,1\}^n$ delete the last component,
$\pi(a, (v_0, \dots, v_n)) = (a, (v_0, \dots, v_{n-1}))$, where a vector of $\{0,1\}^{n+1}$ is a
Boolean tuple `Fin (n + 1) → Bool` and $\pi$ is `fun c => (c.1, Fin.init c.2)`, and let $\pi$ act
on infinite words letter by letter. For every nondeterministic Büchi automaton $\mathcal{A}$ over
$A \times \{0,1\}^{n+1}$ there is a nondeterministic Büchi automaton $\mathcal{B}$ over
$A \times \{0,1\}^n$ with the same states, the same start states and the same accepting states as
$\mathcal{A}$, which on a letter $b$ guesses a letter $c$ with $\pi(c) = b$ and moves as
$\mathcal{A}$ does on $c$: it has a transition from $s$ to $t$ reading $b$ exactly when
$\mathcal{A}$ has a transition from $s$ to $t$ reading some letter $c$ with $\pi(c) = b$. The
language of $\mathcal{B}$ is the image $\pi(L)$ of the language $L$ of $\mathcal{A}$: the
infinite words $\pi(x_0) \pi(x_1) \pi(x_2) \cdots$ with $x_0 x_1 x_2 \cdots$ in $L$. Neither
the alphabet $A$ nor the set of states need be finite; as the states are the same, $\mathcal{B}$
has finitely many states when $\mathcal{A}$ has.

Source: W. Thomas, "Languages, automata, and logic", Bericht 9607, Universität Kiel, 1996, proof
of Theorem 3.1, carried over to infinite words in the proof of Theorem 5.9. -/
theorem exists_buchi_projection {A State : Type*} {n : ℕ}
    (na : Buchi State (A × (Fin (n + 1) → Bool))) :
    ∃ nb : Buchi State (A × (Fin n → Bool)),
      nb.start = na.start ∧ nb.accept = na.accept ∧
      (∀ s b t, nb.Tr s b t ↔ ∃ c, (c.1, Fin.init c.2) = b ∧ na.Tr s c t) ∧
      language nb = (language na).map fun c => (c.1, Fin.init c.2) := by
  refine ⟨{ Tr := fun s b t => ∃ c, (c.1, Fin.init c.2) = b ∧ na.Tr s c t
            start := na.start
            accept := na.accept }, rfl, rfl, fun _ _ _ => Iff.rfl, ?_⟩
  refine ωLanguage.mem_ext fun ys => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ss, ⟨hstart, htr⟩, hacc⟩ := mem_language_iff.mp h
    have htr' : ∀ k, ∃ c : A × (Fin (n + 1) → Bool),
        (c.1, Fin.init c.2) = ys k ∧ na.Tr (ss k) c (ss (k + 1)) := htr
    choose cs hcs using htr'
    refine ⟨⟨cs⟩, mem_language_iff.mpr ⟨ss, ⟨hstart, fun k => (hcs k).2⟩, hacc⟩, ?_⟩
    exact ωSequence.ext fun k => (hcs k).1
  · obtain ⟨xs, hxs, rfl⟩ := h
    obtain ⟨ss, ⟨hstart, htr⟩, hacc⟩ := mem_language_iff.mp hxs
    exact mem_language_iff.mpr ⟨ss, ⟨hstart, fun k => ⟨xs k, rfl, htr k⟩⟩, hacc⟩

end Cslib.Automata.NA.Buchi
