# Riemann–Roch formula for the divisor of a Weil differential

Let $F$ be the function field
of a curve over $K$ (`IsCurveOver K F`). For a divisor $D$ of $F$, let $\ell(D)$ be the dimension
over $K$ of the space $L(D)$ of the $f \in F$ that are $0$ or have order at least $-D(v)$ at every
place $v$, and let $\Omega(D)$ be the space of the $K$-linear forms on the adèles of $F$ that vanish
on $F$ and on the adèles whose component at every place $v$ is $0$ or has order at least $-D(v)$.
Assume that $F$ has a place, that $L(0)$ is finite-dimensional over $K$, and that
$\deg D - \ell(D)$ attains its maximum over all divisors $D$, written $\gamma - 1$, at $D_0$
(`RiemannGenusReachedAt γ D₀`). Let $\varphi \neq 0$ be a Weil differential, an element of some
$\Omega(D)$, and let $W$ be its divisor, the greatest divisor with $\varphi \in \Omega(W)$
(`AlgebraicCurve.hasWeilCanonicalDivisor_of_genusReached`). Then, for every divisor $D$,

$$\ell(D) - \ell(W - D) = \deg D + 1 - \gamma.$$

## Sources

- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009, Theorem 1.5.15.
