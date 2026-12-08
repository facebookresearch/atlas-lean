# V^1 corresponds to extended Frege

In the two-sorted framework, $V^1$ proves the reflection principle of extended Frege ($EF$), every $\Sigma^B_0$-theorem of $V^1$ translates into polynomial-size $EF$ proofs, and $EF$ p-simulates every propositional proof system whose soundness $V^1$ proves.

Let $V^1 = V^0 + \Sigma^B_1\text{-}\mathrm{COMP}$ and let $EF$ denote an extended Frege proof system (equivalently Cook and Nguyen's quantified propositional calculus $G^*_1$ on quantifier-free tautologies).

**Theorem (Cook–Nguyen).**

1. *Propositional translation:* If $\varphi(\bar{x}, \bar{X})$ is a $\Sigma^B_0$-formula and $V^1 \vdash \forall \bar{x}\, \forall \bar{X}\, \varphi(\bar{x}, \bar{X})$, then the propositional translations $\llbracket \varphi \rrbracket_{\bar{m}, \bar{n}}$ admit extended Frege proofs of size polynomial in $\max(\bar{m}, \bar{n}) + 2$, constructible in deterministic polynomial time.
2. *Reflection:* $V^1$ proves the two-sorted reflection principle $\mathrm{RFN}(EF)$ asserting that every $EF$-provable propositional formula is a tautology.
3. *Universality:* For every Cook–Reckhow propositional proof system $P$, if $V^1 \vdash \mathrm{RFN}(P)$, then $EF$ p-simulates $P$.

**Proof sketch.** By free-cut elimination in $\mathrm{LK}^2\text{-}V^1$, a proof of a $\Sigma^B_0$-theorem translates directly into a polynomial-size proof in the tree-like quantified propositional calculus $G^*_1$, which is p-equivalent to extended Frege via Skolemizing $\Sigma^q_1$ witnesses as extension variables. Conversely, $V^1$ defines truth evaluation for circuits and extended Frege proofs by $\Sigma^B_1$-induction over the lines of an $EF$-proof, proving $\mathrm{RFN}(EF)$. Translating a $V^1$-proof of $\mathrm{RFN}(P)$ yields a polynomial-time $EF$-simulation of $P$.

## Depends on

- [Cook–Nguyen two-sorted theory V^1](two-sorted-theory-v1.md)
- [Extended Frege proof systems](../extended-and-substitution-frege/extended-frege-system.md)
- [Reflection principle of a propositional proof system](../optimal-proof-systems-and-incompleteness/reflection-principle-of-a-proof-system.md)

## Proof depends on

- [Witnessing theorem for V^1 and characterization of FP](v1-characterizes-fp.md)
- [Cook's translation of S^1_2-proofs into extended Frege proofs](../bounded-arithmetic-correspondences/cook-translation-of-s21-into-extended-frege.md)
- [Extended Frege is the proof system of S^1_2](../bounded-arithmetic-correspondences/extended-frege-corresponds-to-s21.md)

## Sources

- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter VII, Sections VII.4.1 and VII.5: translating $V^1$ to $G^*_1$ and $EF$; Chapter X, Section X.2: reflection principle and p-simulations for $EF$ and $V^1$).
