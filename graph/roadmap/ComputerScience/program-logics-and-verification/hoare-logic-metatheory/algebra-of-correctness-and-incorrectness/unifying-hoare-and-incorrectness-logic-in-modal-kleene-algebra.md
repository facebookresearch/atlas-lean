# Unifying Hoare and incorrectness logic in modal Kleene algebra

In a modal Kleene algebra with countable joins of tests, over-approximate Hoare logic and under-approximate incorrectness (reverse Hoare) logic embed into the same algebraic framework as opposite inequalities involving the forward diamond operator $\langle a| p$.

For any program element $a \in K$ and tests $p, q \in B$:

- **Hoare partial correctness** $\{p\}\, a\, \{q\}$ is faithfully represented by the upper bound $\langle a| p \le q$ (equivalently $p; a \le a; q$);
- **Incorrectness / reverse Hoare logic** $[p]\, a\, [q]$ is faithfully represented by the lower bound $q \le \langle a| p$.

Both proof systems—including sequential composition, nondeterministic choice, consequence (in opposite directions), and Kleene-star iteration—are derivable directly from the MKA axioms together with countable joins $\bigsqcup_{n \in \mathbb{N}} p_n$ (which yield the under-approximate backwards-variant loop rule from $\langle a| p_n \ge p_{n+1} \implies \langle a^*| p_0 \ge \bigsqcup_n p_n$). Moreover, combining both inequalities $\langle a| p = q$ characterizes exact specifications, and cross-laws relate correctness and incorrectness triples algebraically.

## Depends on

- [Modal Kleene algebra and diamond operators](modal-kleene-algebra-and-diamond-operators.md)
- [Soundness of incorrectness logic](../../incorrectness-logic/soundness-of-incorrectness-logic.md)

## Proof depends on

- [Modal Kleene algebra and diamond operators](modal-kleene-algebra-and-diamond-operators.md)
- [Soundness of incorrectness logic](../../incorrectness-logic/soundness-of-incorrectness-logic.md)

## Sources

- J. Desharnais, B. Möller and G. Struth, "Kleene Algebra with Domain", *ACM Transactions on Computational Logic* 7(4), 2006, pp. 798–833, [DOI 10.1145/1183278.1183285](https://doi.org/10.1145/1183278.1183285), Sections 5–7.
- E. de Vries and V. Koutavas, "Reverse Hoare Logic", *Proceedings of SEFM 2011*, LNCS 7041, Springer, 2011, pp. 155–171, [DOI 10.1007/978-3-642-24690-6_12](https://doi.org/10.1007/978-3-642-24690-6_12), Sections 2–4.
