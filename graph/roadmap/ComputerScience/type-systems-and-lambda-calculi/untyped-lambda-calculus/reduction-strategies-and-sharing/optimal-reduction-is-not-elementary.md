# Asperti–Mairson: optimal reduction is not elementary recursive

Lévy's parallel beta steps cannot be implemented at elementary cost. There are simply typed terms that reach a Boolean normal form in polynomially many family steps, yet no algorithm whatever, with or without sharing, computes their normal forms in time elementary in the step count.

**Theorem (Asperti and Mairson, 2001).** For a lambda term $M$ with a normal form, let $\ell(M)$ be the least number of family steps in a reduction of $M$ to normal form, where one family step contracts all redexes of one Lévy family (a complete development of the set of redexes with a common label in Lévy's labelled calculus). Let $\mathbf{tt} = \lambda x y.\, x$ and $\mathbf{ff} = \lambda x y.\, y$. Then:

(i) There is a problem $Q$ that no deterministic Turing machine decides within $\exp_r(n)$ steps on all inputs of size $n$, for any fixed $r$, where $\exp_0(n) = n$ and $\exp_{r+1}(n) = 2^{\exp_r(n)}$. There is also a polynomial-time map $q \mapsto M_q$ from instances of $Q$ to closed simply typed terms such that $M_q$ normalizes to $\mathbf{tt}$ if $q \in Q$ and to $\mathbf{ff}$ otherwise, and $\ell(M_q) \le p(|q|)$ for a fixed polynomial $p$. The problem $Q$ is the source's Boolean coding of Statman's non-elementary problem.

(ii) Consequently, for every Kalmár-elementary function $f$ there is no deterministic Turing machine that, given any closed simply typed term $M$, outputs its normal form within $f(|M| + \ell(M))$ steps. In particular, no implementation of optimal reduction, sharing graphs included, performs $\ell$ family steps on terms of size $m$ in time bounded by an elementary function of $\ell + m$.

The normal forms in (i) have constant size, so the lower bound does not come from the size of the output.

## Expansion

The witnesses come from Mairson's proof of Statman's theorem. Quantified formulas of higher-order Boolean logic are coded as simply typed terms that compute their truth values, using iteration over Church-encoded finite domains at increasing types. Deciding these formulas is not elementary recursive. The new part of the source is the upper bound on $\ell(M_q)$: it shows that the coded terms reach their Boolean normal forms in a number of family steps bounded by a polynomial in their size, although the corresponding unshared reductions are non-elementarily long.

Part (ii) follows from (i) by a reduction. An algorithm computing normal forms in time $f(|M| + \ell(M))$ would decide $Q$ in time $f(\mathrm{poly}(|q|))$ plus polynomial overhead. Elementary functions are closed under composition with polynomials, so this would contradict (i). The cost model is any model polynomially related to deterministic Turing machines.

Key unstated prerequisites needed before this node is ready for formalization:

- Lévy's labelled calculus, families of redexes and family (parallel $\beta$) steps, with the count $\ell(M)$.
- Kalmár-elementary functions and the tower functions $\exp_r$.
- Mairson's coding of higher-order Boolean formulas as simply typed terms, and the resulting non-elementary lower bound.
- The polynomial bound on the number of families contracted in normalizing the coded terms.

## Depends on

- [Lévy: labelled reduction and optimal derivations](levy-labelled-reduction-and-optimality.md)
- [Statman's theorem on equality of typed terms](../../simply-typed-lambda-calculus/decision-problems-for-simple-types/statman-s-theorem-on-typed-equality.md)

## Proof depends on

- [Lévy: labelled reduction and optimal derivations](levy-labelled-reduction-and-optimality.md)
- [Statman's theorem on equality of typed terms](../../simply-typed-lambda-calculus/decision-problems-for-simple-types/statman-s-theorem-on-typed-equality.md)
- [The finite developments theorem](../solvability-and-bohm-s-theorem/finite-developments-theorem.md)

## Sources

- A. Asperti and H. G. Mairson, "Parallel beta reduction is not elementary recursive", *Information and Computation* 170(1) (2001), 49–80, [https://doi.org/10.1006/inco.2001.2869](https://doi.org/10.1006/inco.2001.2869) (the main theorem: the cost of Lévy's parallel β-reduction is not bounded by any Kalmár-elementary function, proved from a coding of Statman's non-elementary problem whose terms normalize in polynomially many family steps).
