# Coefficient bounds on smaller discs characterize power series convergence

Fix $p\in\mathbb C$, a real number $R>0$, and coefficients $c_n\in\mathbb C$ for $n\ge 0$. The series $\sum_{n=0}^{\infty}c_n(z-p)^n$ converges at every $z$ with $|z-p|<R$ if and only if for every $0<r<R$ there is a constant $M_r>0$ such that

$$|c_n|r^n\le M_r\qquad\text{for all }n\ge 0.$$

The bound may depend on $r$. If $R$ is the radius of convergence, the test does not require a bound at $r=R$: both $\sum_{n\ge0}z^n$ and $\sum_{n\ge0}nz^n$ have radius one, but at $r=1$ the weighted coefficients are bounded for the first series and unbounded for the second.

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): the disc is open, with center $p$ and radius $R$.
- [Modulus of a complex number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): the weight multiplies the complex modulus of the coefficient.
- [Convergence of a series in order](../convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): convergence is convergence of the partial sums in increasing degree; for complex sums this is convergence of both real and imaginary parts.

## Proof depends on

- [Terms of a convergent series tend to zero](../convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum-tendsto-zero.md): for the forward direction, evaluate at $p+r$. Apply the term test to the real and imaginary parts: $c_n r^n\to0$, hence the moduli are bounded.
- [Boundedness of a convergent sequence](../limits-of-real-sequences/convergent-bounded.md): in the forward direction, the sequence $c_n r^n$ tends to zero, so it is bounded; this gives $M_r$.
- [Tail of a geometric series](../convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): for the converse, choose $|z-p|<r<R$. Each term has modulus at most $M_r(|z-p|/r)^n$; the tails of this geometric majorant tend to zero. Thus the partial sums are Cauchy in $\mathbb C$, so (by the Cauchy criterion applied to the real and imaginary parts) the series converges at $z$.
- [Cauchy criterion for convergence on the real line](../limits-of-real-sequences/cauchy-convergence.md): in the converse, the real and imaginary parts of the partial sums are Cauchy sequences of reals, so they converge.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=43), v1.10 (November 5, 2026), §2.3, Proposition 2.3.3, the two examples immediately following the statement, and Figure 2.5, printed p. 43. The printed proof invokes the root test. The term test and geometric comparison above give an independent verification.
- Pinned Mathlib: [a weighted coefficient bound gives a lower bound for the formal radius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ConvergenceRadius.lean#L110-L116) and [boundedness strictly inside the formal radius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ConvergenceRadius.lean#L215-L226).
