# Complexity of the turnpike problem of reconstructing points from pairwise distances

Is there a polynomial-time algorithm that decides, from a multiset of $\binom{n}{2}$ positive integers, whether it is the multiset of pairwise distances of $n$ points on a line, or is this problem NP-complete? It lies in NP, and no polynomial-time algorithm or NP-hardness proof appears in the cited sources.

**Problem.** The input is an integer $n \ge 2$ and a multiset $D$ of $\binom{n}{2}$ positive integers written in binary. For a set $X = \{x_1 < x_2 < \cdots < x_n\} \subset \mathbb{Z}$ write $\Delta X$ for the multiset $\{x_j - x_i : 1 \le i < j \le n\}$. The answer is yes if and only if some $X$ with $|X| = n$ satisfies $\Delta X = D$. Since translating and reflecting $X$ preserves $\Delta X$, one may assume $x_1 = 0$; then every $x_j$ belongs to $D$, so a solution is a certificate of polynomial size and the problem is in NP.

**Question.** Is this decision problem in $\mathsf{P}$? Is it NP-complete? The search version asks for one solution $X$ when one exists.

## Depends on

None.

## Proof depends on

None.

## What would settle it

- A positive answer: a deterministic algorithm deciding the problem in time polynomial in $n$ and the bit length of $D$, for instance with a polynomial bound on the backtracking or a polynomial-time use of polynomial factorization.
- A negative answer: a polynomial-time reduction from an NP-complete problem, which would show NP-completeness; the related problem with missing or extra distances is already known to be NP-complete.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Skiena, Smith and Lemke give a backtracking algorithm that is fast in practice and analyze the number of homometric solutions; Zhang constructs inputs on which this backtracking takes exponential time. Rosenblatt and Seymour relate solutions to factorizations of a polynomial with nonnegative coefficients built from $D$. The variant where the input may contain extra distances, PARTIAL DIGEST SUPERSET, is NP-complete ([PARTIAL DIGEST SUPERSET is NP-complete](../../../../TheoryOfComputation/np-completeness/number-and-packing-problems/partial-digest-superset/partial-digest-superset-np-complete.md)), but this does not resolve the exact version.

## Sources

- S. S. Skiena, W. D. Smith and P. Lemke, "Reconstructing sets from interpoint distances", Proceedings of the 6th ACM Symposium on Computational Geometry (1990), [doi:10.1145/98524.98598](https://doi.org/10.1145/98524.98598).
- J. Rosenblatt and P. D. Seymour, "The structure of homometric sets", SIAM Journal on Algebraic and Discrete Methods 3(3) (1982) 343–350.
- Z. Zhang, "An exponential example for a partial digest mapping algorithm", Journal of Computational Biology 1(3) (1994) 235–239.
- P. A. Pevzner, Computational Molecular Biology: An Algorithmic Approach, MIT Press (2000), Chapter 2.
