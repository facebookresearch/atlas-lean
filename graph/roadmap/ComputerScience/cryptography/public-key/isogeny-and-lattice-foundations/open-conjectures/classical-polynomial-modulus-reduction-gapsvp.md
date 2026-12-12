# Classical Polynomial-Modulus Reduction from Worst-Case GapSVP to LWE

Is there a classical probabilistic polynomial-time reduction from approximating GapSVP or SIVP on $n$-dimensional lattices in the worst case, within a polynomial factor, to LWE in dimension $O(n)$ with polynomial modulus, matching the parameters of Regev's quantum reduction?

**Question.** Use the notation of [Regev's quantum worst-case to average-case reduction](../worst-case-to-average-case-lattice-reductions/regev-worst-case-reduction.md): $\mathrm{LWE}_{n,q,\Psi_\alpha}$ with dimension $n$, modulus $q=q(n)$ and error rate $\alpha=\alpha(n)\in(0,1)$, and the promise problems $\mathrm{GapSVP}_\gamma$ and $\mathrm{SIVP}_\gamma$ of [approximate lattice problems](../worst-case-to-average-case-lattice-reductions/gapsvp-and-sivp.md). Regev gives a quantum polynomial-time reduction from $\mathrm{GapSVP}_\gamma$ and $\mathrm{SIVP}_\gamma$ in dimension $n$ with $\gamma=\widetilde{O}(n/\alpha)$ to search $\mathrm{LWE}_{n,q,\Psi_\alpha}$ whenever $\alpha q>2\sqrt{n}$. The question asks for a classical counterpart with polynomial modulus and no essential loss in dimension: are there polynomials $p_1,p_2$ and a constant $C$ such that, for $q\le p_1(n)$ and suitable $\alpha$ with $\alpha q>2\sqrt{n}$, worst-case $\mathrm{GapSVP}_\gamma$ in dimension $n$ with $\gamma\le p_2(n)$ reduces in classical probabilistic polynomial time to $\mathrm{LWE}_{n',q,\Psi_\alpha}$ with $n'\le Cn$? The same question for $\mathrm{SIVP}_\gamma$ is open for every modulus, including exponential ones.

## Depends on

- [Regev's quantum worst-case to average-case reduction for LWE](../worst-case-to-average-case-lattice-reductions/regev-worst-case-reduction.md)
- [Approximate lattice problems GapSVP and SIVP](../worst-case-to-average-case-lattice-reductions/gapsvp-and-sivp.md)

## Proof depends on

None.

## What would settle it

A classical reduction with the stated parameters for GapSVP (respectively SIVP) settles the corresponding form. Evidence the other way would be a barrier result showing that a class of classical reductions (for example, black-box reductions of a specified form) cannot achieve polynomial modulus with linear dimension; such a result settles the question only for that class.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Peikert gives a classical reduction from $\mathrm{GapSVP}_\gamma$ with $\gamma=\widetilde{O}(n/\alpha)$ to LWE with exponential modulus $q\ge 2^{n/2}$, and with polynomial modulus only from a nonstandard promise variant (see [Peikert's classical reduction](../worst-case-to-average-case-lattice-reductions/peikert-classical-reduction.md)). Brakerski, Langlois, Peikert, Regev and Stehlé reduce LWE with large modulus $q$ in dimension $n$ to LWE with polynomial modulus in dimension $n\log_2 q$, which yields a classical reduction from worst-case lattice problems in dimension about $\sqrt{n}$ to $n$-dimensional LWE with polynomial modulus: the quadratic loss in dimension is what remains open. No classical reduction from SIVP to LWE is known.

## Sources

- O. Regev, "On lattices, learning with errors, random linear codes, and cryptography", *Journal of the ACM* 56(6) (2009); STOC 2005.
- C. Peikert, "Public-key cryptosystems from the worst-case shortest vector problem", STOC 2009.
- Z. Brakerski, A. Langlois, C. Peikert, O. Regev and D. Stehlé, "Classical hardness of learning with errors", STOC 2013, [arXiv:1306.0281](https://arxiv.org/abs/1306.0281): the informal main theorem and the discussion of modulus reduction in the introduction.
