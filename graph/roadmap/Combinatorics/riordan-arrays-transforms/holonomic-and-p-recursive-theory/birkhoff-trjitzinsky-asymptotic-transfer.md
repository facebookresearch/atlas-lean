# Birkhoff–Trjitzinsky formal asymptotic basis for P-recursive sequences

Every homogeneous linear recurrence $\sum_{i=0}^d P_i(n) u(n+i) = 0$ over $\mathbb{C}[n]$ ($P_0 P_d \neq 0$) admits $d$ linearly independent formal series solutions of factorial-exponential-Puiseux type encoding the possible asymptotic scales as $n \to \infty$.

Let $d \ge 1$ and let $P_0, \dots, P_d \in \mathbb{C}[n]$ be polynomials with $P_0 \neq 0$ and $P_d \neq 0$. Consider the order-$d$ linear difference equation

$$
\sum_{i=0}^{d} P_i(n)\, u(n + i) = 0
$$

on tails $n \ge N_0$ (where $N_0 \in \mathbb{N}$ exceeds all nonnegative integer roots of $P_d$, so the space of actual tail solutions has dimension $d$).

**Formal Birkhoff–Trjitzinsky Theorem (Birkhoff 1930; Wimp–Zeilberger 1985):** In the differential-difference ring of formal asymptotic series at $n = \infty$, the order-$d$ recurrence admits $d$ linearly independent formal series solutions, each of the form

$$
\hat{u}(n) = (n!)^{\kappa}\, \omega^n\, \exp\bigl(Q(n^{1/r})\bigr)\, n^{\alpha}\, \sum_{j=0}^{m} (\log n)^j \sum_{s=0}^{\infty} c_{j, s}\, n^{-s / r},
$$

where $\kappa \in \mathbb{Q}$ (a slope of the Newton polygon of the recurrence), $r \in \mathbb{Z}_{>0}$, $\omega \in \mathbb{C}^\times$, $Q(z) = \sum_{t=1}^{r - 1} q_t z^t \in \mathbb{C}[z]$ is a polynomial of degree at most $r - 1$ with $Q(0) = 0$, $\alpha \in \mathbb{C}$, $m \in \mathbb{N}$, and $c_{j, s} \in \mathbb{C}$ (not all $c_{j, 0} = 0$).

## Expansion

This frontier result should be expanded into four modular layers:

1. **Newton polygon and factorial slopes:** Define the Newton polygon of $\sum_{i=0}^d P_i(n) S_n^i$ and prove that the possible factorial exponents $\kappa \in \mathbb{Q}$ and exponential growth bases $\omega \in \mathbb{C}^\times$ are determined by the polygon's edges and edge characteristic polynomials.
2. **Poincaré–Perron theorem:** Establish the constant-limit-coefficient case ($\kappa = 0$, $r = 1$, distinct moduli of characteristic roots $\lambda_1, \dots, \lambda_d$): every actual solution $(u_n)$ either vanishes eventually or satisfies $\lim_{n \to \infty} u_{n + 1} / u_n = \lambda_j$ for some characteristic root $\lambda_j$.
3. **Formal Birkhoff–Trjitzinsky factorization:** Construct the complete $d$-element formal Puiseux-exponential-logarithmic series basis (Birkhoff 1930; Wimp–Zeilberger 1985) via Newton-polygon ramification and Frobenius-type recurrence matching.
4. **Analytic sectorial lifts and connection constants (frontier):** Separate the analytic existence theory (lifting formal series to actual solutions asymptotic along rays via Birkhoff–Trjitzinsky 1933, Immink 1984 multisummability, or Flajolet–Sedgewick transfer for D-finite generating functions) and the connection-constant problem expressing a given initial-value sequence in the asymptotic basis.

## Depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)

## Proof depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)

## Sources

- G. D. Birkhoff, "Formal theory of irregular linear difference equations," *Acta Math.* 54 (1930), 205–246, <https://doi.org/10.1007/BF02547522>.
- G. D. Birkhoff and W. J. Trjitzinsky, "Analytic theory of singular difference equations," *Acta Math.* 60 (1933), 1–89, <https://doi.org/10.1007/BF02398269>.
- J. Wimp and D. Zeilberger, "Resurrecting the asymptotics of linear recurrences," *J. Math. Anal. Appl.* 111 (1985), 162–176 (§2–§3), <https://doi.org/10.1016/0022-247X(85)90209-4>.
