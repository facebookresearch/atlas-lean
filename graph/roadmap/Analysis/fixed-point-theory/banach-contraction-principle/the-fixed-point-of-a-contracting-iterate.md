# The fixed point of a contracting iterate

Let $X$ be a nonempty complete metric space, let $f:X\to X$, and let $n$ be a natural number. If the iterate $f^n$ is contracting with constant $K<1$, then its Banach fixed point $y$ is also a fixed point of $f$:

$$f(y)=y.$$

The contraction hypothesis is on the iterate, not on $f$ itself.

## Sources

- Mathlib, [`ContractingWith.isFixedPt_fixedPoint_iterate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L318 "ContractingWith.isFixedPt_fixedPoint_iterate"), for the metric-space statement.
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=280), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §9.4, proof of Theorem 9.12, p. 269, uses this identification for a positive block length on a closed Banach subset.
