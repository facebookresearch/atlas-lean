# Disjunctions of essentially undecidable theories are essentially undecidable

Two first-order theories can be combined into a disjunction-like theory that is governed by a fresh propositional switch. This page asks whether that combination of two essentially undecidable theories is again essentially undecidable.

**Setting.** Theories are one-sorted first-order theories in a finite signature, each given by a recursively enumerable set of axioms; a theory is identified with its set of theorems. A theory is *decidable* when some algorithm decides, for every sentence of its language, whether that sentence is a theorem of the theory, and *undecidable* otherwise. A theory is *consistent* when it does not prove a contradiction. An *extension* of a theory in the same language is a theory in that language that proves every theorem of the given theory. A first-order theory $U$ is *essentially undecidable* if every consistent extension of $U$ in the same language is undecidable. For theories $U$ and $V$, $U \curlyvee V$ is the theory in the disjoint union of their languages plus a fresh $0$-ary predicate $P$, axiomatized by $P \to \varphi$ for the axioms $\varphi$ of $U$ and $\neg P \to \psi$ for the axioms $\psi$ of $V$.

**Theorem.** If $U$ and $V$ are essentially undecidable, then so is $U \curlyvee V$.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Consistent set of formulas](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)

## Proof depends on

- [Essential undecidability characterized by interpretation](essential-undecidability-characterized-by-interp.md)

## Expansion

A consistent decidable extension $T$ of $U \curlyvee V$ is consistent with $P$ or with $\neg P$. Then $T + P$ interprets $U$, or $T + \neg P$ interprets $V$, which contradicts [Essential undecidability characterized by interpretation](essential-undecidability-characterized-by-interp.md).

## Sources

- J. Murwanashyaka, F. Pakhomov and A. Visser, "There are no minimal essentially undecidable theories", *Journal of Logic and Computation* 34(6):1159–1171, 2024, doi:10.1093/logcom/exad005; read as arXiv:2207.08174v2, <https://arxiv.org/abs/2207.08174v2>: Theorem 2.2(ii) in Section 2.
