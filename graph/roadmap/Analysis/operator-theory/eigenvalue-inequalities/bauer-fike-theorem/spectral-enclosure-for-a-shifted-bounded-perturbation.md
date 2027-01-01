# A shifted disk enclosure for bounded perturbations of an unbounded self-adjoint operator

Let $A$ be a self-adjoint operator, not necessarily bounded, on a nonzero separable complex Hilbert space. Let $B$ be bounded and everywhere defined, $z_0\in\mathbb C$, and $r\ge0$. If $\|B-z_0I\|\le r$, then the spectrum of $A+B$ on $D(A)$ satisfies

$$\sigma(A+B)\subseteq\{\lambda+z_0+w:\lambda\in\sigma(A),\ |w|\le r\}.$$

In particular the disk is closed, and $B$ is not required to be symmetric. The conclusion is a one-sided inclusion for the full spectrum, not just a statement about eigenvalues.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness, $A$ equal to its adjoint including the domain.
- [Spectrum and eigenvalues of a closed operator](../trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the operator norm of $B-z_0I$.

## Proof depends on

- [Closedness of the adjoint, and the closure as the double adjoint](../../symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md): $A$ is closed.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): the resolvent of $A$.
- [The operator norm is submultiplicative](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)

## Related topics

- [Attained form of the Bauer–Fike theorem for normal operators](exists-mem-spectrum-norm-sub-le.md): for a bounded normal starting operator the related result uses its compact spectrum; the starting operator here may be unbounded but is self-adjoint.

## Expansion

- Invertibility of $I+X$ for a bounded $X$ with $\|X\|<1$, by the geometric series (posed in Teschl, first bullet of Problem 2.18, §2.4, p. 88).
- The resolvent bound $\|(A-wI)^{-1}\|\le1/\operatorname{dist}(w,\sigma(A))$ for a self-adjoint $A$ (posed in Teschl, Problem 3.5, p. 111; from (2.75)–(2.77), p. 84).
- Closedness of $A+B$ on $D(A)$ for a closed $A$ and a bounded $B$, and closedness of the spectrum.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=123), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Problem 3.6, printed p. 111, for the setting: a self-adjoint $A$ and a bounded $B$ with $\|B-z_0I\|\le r$; the problem poses the enclosure with the ball $B_r(z_0)$ of the book's notation. The main result is derived here.
