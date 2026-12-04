# Hilbert's eighth problem: problems of prime numbers

Hilbert's eighth problem is about three statements on the prime numbers. It asks for a proof of the Riemann hypothesis, that every zero of the Riemann zeta function other than the negative even integers has real part $\tfrac12$. It asks whether Goldbach's conjecture, that every even integer $n \ge 4$ is the sum of two primes, and the twin prime conjecture, that there are infinitely many primes $p$ with $p + 2$ prime, are true. For Goldbach's problem this is the standard reading; the English translation of the lecture says "every integer". It also asks for the consequences of the first for the error term in the prime number theorem, for a common generalization of the other two to linear equations in two primes, and for the extension of the theory to the prime ideals of a number field (Problem 8, pp. 456–457). The Riemann hypothesis is proved: L. Alpöge released a proof as a Lean library on 20 November 2026, and the theorem that the library proves is Mathlib's statement of the hypothesis. Goldbach's conjecture and the twin prime conjecture are open.

The problem has no single statement. Its first part has pages of its own, the [statement of the Riemann hypothesis](../../../zeta-l-functions/riemann-zeta/riemann-hypothesis-statement.md) and the [Riemann hypothesis](../../../zeta-l-functions/riemann-zeta/zeros-of-the-riemann-zeta-function/riemann-hypothesis.md), which states it as a theorem; the two conjectures are stated here.

## Idea

The primes thin out in a regular way: about $x / \log x$ of the numbers up to $x$ are prime, and the logarithmic integral $\operatorname{li}(x)$ is a better approximation. Riemann expressed the difference through the zeros of the zeta function, and the further to the left the zeros lie, the smaller the error. The zeros other than the negative even integers are mirror images of one another in the line of real part $\tfrac12$, so the best that can happen is that all of them lie on this line. The first part of the problem is the statement that they do, and it is about how many primes there are. By a theorem of von Koch it gives an error of at most a constant times $\sqrt{x} \log x$.

Goldbach's conjecture and the twin prime conjecture are about where the primes are, and counting alone does not reach them. The count suggests that both are true with room to spare: an even number $n$ should have about $n / (\log n)^2$ representations as a sum of two primes, and there should be about $x / (\log x)^2$ twin primes up to $x$, each up to an explicit factor, which for Goldbach depends on the odd primes dividing $n$. Hardy and Littlewood made these predictions precise. Weaker statements are theorems, such as [bounded gaps between primes](../../prime-gaps-short-intervals/bounded-gaps-between-primes/zhang2014-upper-bound.md).

## Statements

- [Hilbert's eighth problem](hilbert-s-eighth-problem.md)
- [Goldbach's conjecture](goldbach-conjecture.md): the third item of the problem, an open question
- [Twin prime conjecture](twin-prime-conjecture.md): the fourth item of the problem, an open question

## In Mathlib

- [The Dedekind zeta function of a number field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/DedekindZeta.lean#L50 "NumberField.dedekindZeta")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 8, pp. 456–457. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- L. Alpöge, a proof of the Riemann hypothesis released on 20 November 2026 as a Lean library, <https://alpo.ge/remark.pdf>; its theorem `riemannHypothesis` proves Mathlib's `RiemannHypothesis`. The Lean source is mirrored, with the statement in the file `src/Challenge.lean`, which imports only Mathlib, at <https://github.com/leanprover-community/riemann-hypothesis/tree/79c751e0b0a5ea3bbfc20198c852fa85f28661e6>.
- Lean FRO and Mathlib Initiative, *Lean verification of the Riemann Hypothesis*, joint statement, Lean community blog, 21 November 2026, <https://leanprover-community.github.io/blog/posts/riemann-hypothesis/>: the theorem proved in the library is exactly Mathlib's statement of the Riemann hypothesis, by a comparison with the tools `comparator` and `con-leche --compare`, and the exported proof passes Lean's kernel, the checkers `con-leche` and `con-ron`, and independent checkers contributed by third parties.
- H. von Koch, *Sur la distribution des nombres premiers*, Acta Math. 24 (1901), 159–182.
- G. H. Hardy and J. E. Littlewood, *Some problems of 'Partitio numerorum'; III: On the expression of a number as a sum of primes*, Acta Math. 44 (1923), 1–70.
- H. L. Montgomery, *Problems concerning prime numbers (Hilbert's problem 8)*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 307–310.
