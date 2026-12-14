# Volpano–Irvine–Smith: a sound type system for secure information flow

A type system in the style of Denning's analysis guarantees security: in a well-typed imperative program the final values of low variables never depend on the initial values of high variables.

**Theorem (Volpano, Irvine and Smith, 1996).** Let commands of a simple imperative language be typed in a system in which every variable carries a security level from a lattice $(\mathcal{L}, \le)$, expressions are typed by the join of the levels of their free variables, assignments require the level of the expression to be below the level of the assigned variable, and the body of a conditional or loop with a guard of level $\ell$ must be typable at a level at least $\ell$. If a command $c$ is well typed and $\sigma_1, \sigma_2$ are two initial states that agree on all variables of level at most $\ell$, then whenever $c$ terminates in states $\sigma_1'$ and $\sigma_2'$ from $\sigma_1$ and $\sigma_2$ respectively, $\sigma_1'$ and $\sigma_2'$ agree on all variables of level at most $\ell$. The guarantee is termination-insensitive: no claim is made when one of the two runs diverges.

## Expansion

A formalization proves the result by induction on the typing derivation together with the operational semantics, using two lemmas: a confinement lemma stating that a command typable at level $\ell$ only assigns to variables of level at least $\ell$, and a simple security lemma for expressions stating that an expression of level $\ell$ depends only on variables of level at most $\ell$.

The statement must fix the observation relation (agreement below a level), the termination-insensitivity convention, and the exact typing rules, since small changes to the rules for loops change the theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- The lattice of security levels and the typing rules for expressions and commands.
- The confinement lemma bounding the levels of variables a typable command may assign.
- The low-equivalence relation on states and the termination-insensitive formulation of noninterference.

## Depends on

- [Syntactic type soundness](../type-soundness/syntactic-type-soundness.md)

## Proof depends on

- [Syntactic type soundness](../type-soundness/syntactic-type-soundness.md)
- [Simple type assignment à la Curry](../simply-typed-lambda-calculus/decision-problems-for-simple-types/simple-type-assignment-a-la-curry.md)

## Sources

- D. Volpano, C. Irvine and G. Smith, "A sound type system for secure flow analysis", Journal of Computer Security 4(2–3), 1996, 167–187, [https://doi.org/10.3233/JCS-1996-42-304](https://doi.org/10.3233/JCS-1996-42-304) (Section 5 — soundness and the noninterference corollary).
