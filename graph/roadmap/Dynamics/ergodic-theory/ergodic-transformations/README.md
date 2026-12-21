# Ergodic transformations

A self-map of a measured space is ergodic for its measure if it is measurable, preserves that measure by pushforward, and every null-measurable set agreeing almost everywhere with its own preimage is either null or conull. A null-measurable set agrees with a measurable set outside a null set.

## Idea

An invariant set and its complement would separate the dynamics into two parts. Ergodicity rules out this separation when both parts have positive measure, even if invariance only holds up to null sets.

## Statements

- [Invariant sets modulo null sets](invariant-sets-modulo-null-sets.md) — `Ergodic`.

## In Mathlib

- [`Mathlib/Dynamics/Ergodic/Function`: almost-everywhere constancy of invariant observables](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/Function.lean#L71 "Ergodic.ae_eq_const_of_ae_eq_comp₀")
