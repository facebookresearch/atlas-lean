# Schoof's theorem: deterministic polynomial-time point counting on elliptic curves over finite fields

The number of rational points on an elliptic curve over a finite field $\mathbb{F}_q$ of characteristic $p \neq 2, 3$ can be computed deterministically in polynomial time in $\log q$.

**Theorem (Schoof, 1985).** Let $\mathbb{F}_q$ be a finite field of characteristic $p \neq 2, 3$, and let $E / \mathbb{F}_q$ be an elliptic curve given by a short Weierstrass equation $y^2 = x^3 + A x + B$ ($A, B \in \mathbb{F}_q$, $4A^3 + 27B^2 \neq 0$). Then the cardinality $|E(\mathbb{F}_q)| = q + 1 - t$ (equivalently, the Frobenius trace $t$) can be computed deterministically in time

$$
O\!\left((\log q)^9\right)
$$

bit operations (in particular, deterministic polynomial time in $\log q$).

## Depends on

- [Frobenius trace](frobenius-trace.md)

## Proof depends on

- [Hasse bound](../hasse-bound/hasse-bound.md)

## Expansion

Formalize, for odd primes $\ell \neq p$, division polynomials $\psi_\ell(x) \in \mathbb{F}_q[x]$ whose roots are the $x$-coordinates of nontrivial $\ell$-torsion points $E(\overline{\mathbb{F}}_q)[\ell]$, and the characteristic equation of the $q$-power Frobenius endomorphism $\phi^2 - t \phi + q = 0$ on $E(\overline{\mathbb{F}}_q)[\ell]$. Using the Hasse bound $|t| \le 2\sqrt{q}$ ([Hasse bound](../hasse-bound/hasse-bound.md)), choose odd primes $\ell \neq p$ up to $L = O(\log q)$ satisfying $\prod_{\ell \le L} \ell > 4\sqrt{q}$; letting $q_\ell = q \bmod \ell$, evaluate the group-law equation $(\phi^2 + q_\ell)(x, y) = t_\ell \phi(x, y)$ in the quotient ring $\mathbb{F}_q[x, y] / (\psi_\ell(x), y^2 - x^3 - Ax - B)$ over $0 \le t_\ell < \ell$ to determine $t \bmod \ell$ in polynomial time, and recover $t$ uniquely via the Chinese Remainder Theorem.

## Sources

- R. Schoof, "Elliptic curves over finite fields and the computation of square roots mod $p$", *Mathematics of Computation* 44(170) (1985), 483–494.
