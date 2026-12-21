# Independent reciprocals of translates

If $x$ is transcendental in a field extension $E/F$, the reciprocals of $x-a$, indexed by all $a\in F$, form a linearly independent family over $F$.

## Idea

[Clear the finitely many denominators](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/LinearIndependent.lean#L28 "Transcendental.linearIndependent_sub_inv") in a proposed relation. In the resulting polynomial identity, substituting one of the constants kills every term except the one belonging to it.

## Statements

- [Linear independence of shifted reciprocals](reciprocal-family.md) — `Transcendental.linearIndependent_sub_inv`.
