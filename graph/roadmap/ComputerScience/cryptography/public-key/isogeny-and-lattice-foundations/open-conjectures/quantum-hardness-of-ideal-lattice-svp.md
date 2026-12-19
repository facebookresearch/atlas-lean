# Quantum Hardness of Polynomial-Factor SVP on Ideal Lattices

Is there a quantum polynomial-time algorithm that, given an ideal lattice of a cyclotomic number field of degree $n$, finds a nonzero lattice vector at most a polynomial factor in $n$ longer than the shortest one?

**Question.** For $m\ge 2$ let $K=\mathbb{Q}(\zeta_m)$ with ring of integers $R=\mathbb{Z}[\zeta_m]$ and degree $n=\varphi(m)$, and let $\sigma:K\to\mathbb{C}^n$ be the canonical embedding. An ideal lattice is $\sigma(I)$ for a nonzero fractional ideal $I$ of $K$, given by a $\mathbb{Z}$-basis of rational vectors, and $\lambda_1(I)$ is the least Euclidean length $\lVert\sigma(x)\rVert$ over nonzero $x\in I$. The search problem $\gamma$-Ideal-SVP asks for a nonzero $x\in I$ with $\lVert\sigma(x)\rVert\le\gamma\,\lambda_1(I)$. Is there a constant $c$ and a quantum algorithm that solves $n^{c}$-Ideal-SVP for all ideals of all cyclotomic fields (or, in the most studied case, of power-of-two cyclotomic fields, $m=2n$) in time polynomial in $n$ and the bit size of the input basis, with success probability at least $2/3$?

The decision problem GapSVP is not the right target here: Lyubashevsky, Peikert and Regev observe that on ideal lattices of such fields $\lambda_1$ is pinned, up to a factor about $\sqrt{n}$, by the norm of the ideal, so GapSVP with that factor is easy, and the worst-case hardness of Ring-LWE is stated for search problems on ideal lattices.

## Depends on

- [Approximate lattice problems GapSVP and SIVP](../worst-case-to-average-case-lattice-reductions/gapsvp-and-sivp.md)
- [Hardness of Ring-LWE from worst-case problems on ideal lattices](../worst-case-to-average-case-lattice-reductions/ring-lwe-hardness.md)

## Proof depends on

None.

## What would settle it

A quantum polynomial-time algorithm for $n^{c}$-Ideal-SVP on cyclotomic ideal lattices settles the question positively and removes the known worst-case basis of Ring-LWE security (it would not by itself break Ring-LWE). A negative answer would need evidence of quantum hardness, such as a quantum reduction from a problem believed hard for quantum computers to polynomial-factor Ideal-SVP; an unconditional proof is out of reach, since it would separate BQP from NP.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Lyubashevsky, Peikert and Regev give a quantum reduction from polynomial-factor approximate SIVP (which for ideal lattices agrees with SVP up to small factors) on ideal lattices to search Ring-LWE. Cramer, Ducas and Wesolowski find, in quantum polynomial time and under number-theoretic assumptions, vectors within a factor $\exp(\widetilde{O}(\sqrt{m}))$ of the shortest in any cyclotomic ideal lattice of conductor $m$, a factor out of reach for generic lattices but far from polynomial. No quantum polynomial-time algorithm for polynomial factors is known.

## Sources

- V. Lyubashevsky, C. Peikert and O. Regev, "On ideal lattices and learning with errors over rings", *Journal of the ACM* 60(6) (2013), [doi:10.1145/2535925](https://doi.org/10.1145/2535925).
- R. Cramer, L. Ducas and B. Wesolowski, "Mildly short vectors in cyclotomic ideal lattices in quantum polynomial time", *Journal of the ACM* 68(2) (2021), [doi:10.1145/3431725](https://doi.org/10.1145/3431725).
