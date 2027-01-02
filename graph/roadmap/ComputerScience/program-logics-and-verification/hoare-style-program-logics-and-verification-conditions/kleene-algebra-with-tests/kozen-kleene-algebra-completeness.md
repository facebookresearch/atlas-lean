# Kozen's completeness theorem for Kleene algebra

An equation between regular expressions holds in every Kleene algebra if and only if the two expressions denote the same regular language, so Kozen's finite axiomatization of Kleene algebra is complete for the equational theory of regular events.

**Theorem (Kozen, 1994).** A Kleene algebra is an idempotent semiring $(K, +, \cdot, 0, 1)$ with a unary operation ${}^*$ satisfying $1 + a a^* \le a^*$, $1 + a^* a \le a^*$, and the induction laws $b + a x \le x \Rightarrow a^* b \le x$ and $b + x a \le x \Rightarrow b a^* \le x$, where $x \le y$ means $x + y = y$. For regular expressions $e, f$ over a finite alphabet $\Sigma$, the equation $e = f$ holds in every Kleene algebra (under every interpretation of the letters) if and only if $L(e) = L(f)$, where $L$ maps an expression to the regular language it denotes. In particular the free Kleene algebra on $\Sigma$ is the algebra of regular languages over $\Sigma$.

## Expansion

Soundness holds because the regular languages form a Kleene algebra. For completeness, each expression is represented by a matrix over the Kleene algebra encoding a finite automaton; using the fact that matrices over a Kleene algebra form a Kleene algebra, the axioms prove the equivalence of an expression with its automaton, and then determinization and minimization of automata are carried out inside the equational theory by simulation arguments with the induction laws, so that two expressions with the same language are provably equal to the same minimal automaton.

Key unstated prerequisites needed before this node is ready for formalization:

- Kleene algebras of square matrices over a Kleene algebra and the star of a block matrix
- Algebraic simulations between automata representing determinization and minimization

## Depends on

- [Kleene's theorem: DFA languages are regex-denoted](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/exists-regex-of-dfa.md)

## Proof depends on

- [Kleene's theorem: DFA languages are regex-denoted](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/exists-regex-of-dfa.md)
- [Myhill–Nerode theorem, quotient form](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/is-regular-iff-finite-nerode-class.md)

## Sources

- D. Kozen, "A completeness theorem for Kleene algebras and the algebra of regular events", Information and Computation 110(2) (1994), 366–390, [doi:10.1006/inco.1994.1037](https://doi.org/10.1006/inco.1994.1037) (main theorem).
