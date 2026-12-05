# A relative perturbation preserves a fixed resolvent quantitatively

Let $A$ be closed on a nonzero complex Banach space $E$, let $\lambda\in\rho(A)$, and let $B$ be $A$-bounded on $D(A)$. If $|z|\,\|BR(\lambda,A)\|<1$, then $A+zB$ is closed on $D(A)$, $\lambda\in\rho(A+zB)$, and

$$
R(\lambda,A+zB)=R(\lambda,A)(I-zBR(\lambda,A))^{-1},\qquad \|R(\lambda,A+zB)\|\le\frac{\|R(\lambda,A)\|}{1-|z|\,\|BR(\lambda,A)\|}.
$$

## Proof sketch

Write $R=R(\lambda,A)$ and put $T=\lambda I-A$. The relative bound $\|Bu\|\le a\|Au\|+b\|u\|$ and $AR=\lambda R-I$ give $\|BR\|\le a(1+|\lambda|\|R\|)+b\|R\|$. On $D(A)$, $\|zBu\|\le |z|\,\|BR\|\,\|Tu\|$, so in Kato’s convention the perturbation $-zB$ has constants $a_{\mathrm K}=0$ and $b_{\mathrm K}=|z|\,\|BR\|$ relative to $T$. The factorization $\lambda I-A-zB=(I-zBR)T$ has a bounded invertible first factor by the Neumann series. The product is closed because multiplying by the bounded inverse of that factor preserves convergence of the graph; the series gives the norm bound.

## Depends on

- [Resolvents of closed Banach-space operators](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/closed-banach-operator-resolvent.md)
- [Relative operator bounds](../../self-adjoint-perturbation/relative-operator-bound.md)

## Proof depends on

- [Neumann-series inversion for bounded operators](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/bounded-operator-neumann-series.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), IV Theorem 1.16, (1.30)–(1.33), p. 196 (apply it to $T=\lambda I-A$ with the relative bound above); IV Theorem 3.17, (3.12)–(3.13), p. 214 (the sufficient estimate expressed in terms of the original $A$-bound).
