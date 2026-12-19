# Birkhoff–Trjitzinsky formal asymptotic basis

Let $d \ge 1$ and let $P_0,\ldots,P_d \in \mathbb{C}[n]$, with $P_0P_d \ne 0$. In the ring of formal asymptotic series at infinity, the recurrence

$$
\sum_{i=0}^{d}P_i(n)u(n+i)=0
$$

has $d$ formally linearly independent solutions. Each can be written in factorial-exponential-Puiseux-logarithmic form

$$
\widehat u(n)=(n!)^\kappa\omega^n\exp\!\bigl(Q(n^{1/r})\bigr)n^\alpha
\sum_{j=0}^{m}(\log n)^j\sum_{s=0}^{\infty}c_{j,s}n^{-s/r},
$$

where $\kappa\in\mathbb{Q}$, $r\in\mathbb{Z}_{>0}$, $\omega\in\mathbb{C}^{\times}$, $Q\in\mathbb{C}[z]$ has $Q(0)=0$ and degree at most $r-1$, $\alpha\in\mathbb{C}$, $m\in\mathbb{N}$, and the leading coefficients $c_{j,0}$ do not all vanish. Following Wimp and Zeilberger's Definition 3, formal linear independence means that their formal Casoratian is nonzero.

## Depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)
- [Newton polygon slopes and characteristic roots of a polynomial recurrence](newton-polygon-factorial-slopes.md)

## Proof depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)
- [Newton polygon slopes and characteristic roots of a polynomial recurrence](newton-polygon-factorial-slopes.md)

## Sources

- G. D. Birkhoff, "Formal theory of irregular linear difference equations," *Acta Mathematica* 54 (1930), 205–246, §§2 and 11, especially pp. 236–238, <https://doi.org/10.1007/BF02547522>.
- J. Wimp and D. Zeilberger, "Resurrecting the asymptotics of linear recurrences," *Journal of Mathematical Analysis and Applications* 111 (1985), 162–176, §2, Definitions 1 and 3 and Theorem 1, <https://doi.org/10.1016/0022-247X(85)90209-4>.
