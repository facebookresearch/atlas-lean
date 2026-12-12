# A shifted disk enclosure for bounded perturbations of an unbounded self-adjoint operator

Let $A$ be a self-adjoint operator, not necessarily bounded, on a nonzero separable complex Hilbert space. Let $B$ be bounded and everywhere defined, $z_0\in\mathbb C$, and $r\ge0$. If $\|B-z_0I\|\le r$, then the spectrum of $A+B$ on $D(A)$ satisfies

$$\sigma(A+B)\subseteq\{\lambda+z_0+w:\lambda\in\sigma(A),\ |w|\le r\}.$$

In particular the disk is closed, and $B$ is not required to be symmetric. The conclusion is a one-sided inclusion for the full spectrum, not just a statement about eigenvalues.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): $A$ equals its Hilbert adjoint including its domain. A resolvent point of $T$ is a complex $z$ for which $T-zI$ maps $D(T)$ bijectively onto the Hilbert space with bounded inverse; the spectrum is its complement.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/bounded-linear-operator.md): the norm bound concerns the difference from a scalar multiple of the identity. Bounded addition leaves the operator domain unchanged and preserves closedness.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/separable-unbounded-spectral-multiplication.md): set $w=z-z_0$ and $d=\operatorname{dist}(w,\sigma(A))$. The spectrum is a nonempty closed subset of the real line, so a nearest spectral point exists even if the spectrum is unbounded: a minimizing sequence can be confined to a compact interval. Outside the asserted enclosure $d>r$. In the multiplication representation, the essential range of the real multiplier is $\sigma(A)$ and $(A-wI)^{-1}$ multiplies by the reciprocal of the shifted multiplier. Its norm is at most $1/d$.
- [The operator norm is submultiplicative](../../bounded-operators/operator-norm-submultiplicative.md): put $E=B-z_0 I$, $R=(A-wI)^{-1}$. On $D(A)$ the exact factorization is $A+B-zI=(I+ER)(A-wI)$. The first factor differs from the identity by an operator of norm at most $r/d<1$. Its inverse is the norm-convergent geometric series $\sum_{j\ge0}(-ER)^j$, as is seen by multiplying the partial sums on either side and letting the remainder tend to zero. Thus $R(I+ER)^{-1}$ is a bounded inverse on the full space with values in $D(A)$. This excludes every point outside the enclosure.

## Related topics

- [Attained form of the Bauer–Fike theorem for normal operators](exists-mem-spectrum-norm-sub-le.md): for a bounded normal starting operator the related result uses its compact spectrum; the starting operator here may be unbounded but is self-adjoint.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=123), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Problem 3.6, printed p. 111. The shifted spectral enclosure is posed as an exercise in Problem 3.6, printed p. 111. The exact self-adjoint resolvent norm is posed as an exercise in Problem 3.5 on the same page; only its upper bound is needed here, and it follows from the multiplication formula and essential-range description (2.75)–(2.77), p. 84. Invertibility of the identity plus a strict contraction is posed as an exercise in the first bullet of Problem 2.18, §2.4, p. 88; the geometric-series argument above proves that step.
