# Effective size of the finite island model

In the [finite island model](identity-recursion-of-the-finite-island-model.md) with $d \ge 2$ demes of
$N \ge 1$ diploid individuals and migration rate $m$, let

$$\bar F(t) = \frac{1}{d} F_0(t) + \Bigl(1 - \frac{1}{d}\Bigr) F_1(t), \qquad
F_{ST}(t) = \frac{F_0(t) - \bar F(t)}{1 - \bar F(t)}$$

be the mean identity by descent of two distinct gene copies, each taken from a uniformly chosen deme, and the
correlation of identity within demes. If $0 < m < 1$, let $\lambda$ be the largest eigenvalue of the matrix
$A$ of that recursion. Then $\lambda < 1$; as $t \to \infty$,

$$\frac{F_k(t + 1) - F_k(t)}{1 - F_k(t)} \to 1 - \lambda \quad (k = 0, 1), \qquad
\frac{\bar F(t + 1) - \bar F(t)}{1 - \bar F(t)} \to 1 - \lambda;$$

and $F_{ST}(t)$ converges to a limit $F_{ST}^{\infty}$ with

$$1 - \lambda = \frac{1 - F_{ST}^{\infty}}{2dN},$$

so that the [eigenvalue effective size](../effective-population-size/effective-population-size-definitions.md)
$N_e = 1/(2(1 - \lambda))$ is $dN/(1 - F_{ST}^{\infty})$. If $m = 0$, then
$(\bar F(t + 1) - \bar F(t))/(1 - \bar F(t)) \to 0$, so the effective size defined by
$\Delta\bar F = (1 - \bar F)/(2N_e)$, Whitlock and Barton's (2), tends to infinity; $A$ then has the
eigenvalue $1$.

## Remarks

For every $t$, the one-generation identity of the proof sketch says that the effective size that Whitlock and
Barton define by $\Delta\bar F = (1 - \bar F)/(2N_e)$, their (2), is $dN/(1 - F_{ST}(t))$; they state the
island-model case as $N_e = \bar N n/(1 - F_{ST})$ (p. 431), as Wright (1939) had it, as they cite it. When
$m = (d - 1)/d$, $F_0 = F_1$ by the recursion's last clause, so $F_{ST}(t) = 0$ for every $t$,
$\lambda = 1 - 1/(2dN)$ and $N_e = dN$. Whitlock and Barton do not state $\lambda < 1$ separately; it
follows from the row sums of $A$, as in the proof sketch.

The source assumes a migration matrix that is neither reducible nor periodic, in which some individuals stay
in their deme (p. 432); for the island model this holds when $0 < m < 1$. At $m = 1$ with $d = 2$ the matrix is
periodic, every gene copy changes deme, and, as at $m = 0$, $F_1(t) = 0$ for every $t$.

$F_{ST}^{\infty}$ is the limiting correlation of identity within demes in a model without mutation, in which
$F_0(t)$ and $F_1(t)$ tend to $1$. It is a different quantity from the
[equilibrium $F_{ST}$ of Wright's island model](island-equilibrium.md), the equilibrium identity within a deme
that receives migrants from an infinite pool.

## Proof sketch

Summing the two equations of the recursion with weights $1/d$ and $1 - 1/d$, and using
$s_0 + (d - 1) s_1 = 1$, gives $\bar F(t + 1) = \bar F(t) + (1 - F_0(t))/(2dN)$. This is Whitlock and Barton's
(7) when every deme keeps its size, so that the term in the variation of the demes' output vanishes. Since
$1 - F_0(t) = (1 - \bar F(t))(1 - F_{ST}(t))$ and $1 - \bar F(t) > 0$, for every $t$

$$\frac{\bar F(t + 1) - \bar F(t)}{1 - \bar F(t)} = \frac{1 - F_{ST}(t)}{2dN},$$

their (8) and (9) for the island model. For $0 < m < 1$ every entry of $A$ is positive, so by the
[Perron–Frobenius theorem](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
$\lambda$ is a simple eigenvalue larger than the modulus of the other, with an eigenvector $y$ of positive
entries, and
$(h_0(t), h_1(t)) = A^t (1, 1)^{\top} = c\lambda^t y + o(\lambda^t)$ with $c > 0$, as in Whitlock and Barton's
Appendix, (A1). Hence the three ratios converge to $1 - \lambda$,
$F_{ST}(t) \to 1 - y_0/(y_0/d + (1 - 1/d) y_1)$, and the identity above gives
$1 - \lambda = (1 - F_{ST}^{\infty})/(2dN)$. Also $\lambda < 1$, since the row sums of $A$,
$1 - s_0/(2N)$ and $1 - s_1/(2N)$, are below $1$. If $m = 0$, then $s_0 = 1$ and $s_1 = 0$, so
$A = \operatorname{diag}(1 - 1/(2N), 1)$, $F_1(t) = 0$ for every $t$ while $F_0(t) \to 1$, and the ratio
$(1 - F_0(t))/(2dN(1 - \bar F(t)))$ tends to $0$.

## Depends on

- [Identity-by-descent recursion of the finite island model](identity-recursion-of-the-finite-island-model.md)
- [Inbreeding, variance and eigenvalue effective population sizes](../effective-population-size/effective-population-size-definitions.md)

## Proof depends on

- [Identity-by-descent recursion of the finite island model](identity-recursion-of-the-finite-island-model.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Sources

- M. C. Whitlock and N. H. Barton, "The effective size of a subdivided population", *Genetics* 146 (1997),
  427–441, <https://doi.org/10.1093/genetics/146.1.427>: pp. 428–429 and Appendix, (A1), p. 441 (with a fixed
  matrix of identity recursions, identities converge to $1 - y_{ij}\lambda_1^t$ and the rate
  $(F_{ij,t+1} - F_{ij,t})/(1 - F_{ij,t})$ converges to $1 - \lambda_1 = 1/(2N_e)$ for every $i, j$); p. 429,
  (2) (effective size from $\Delta\bar F$); pp. 430–431, (5)–(9) (the mean identity, its one-generation
  increase, and the effective size $N_e = \bar N n/(1 - F_{ST})$ of the island model with constant deme size);
  p. 432 (the migration matrix neither reducible nor periodic; a reducible one gives a rate of loss that is
  ultimately zero and an infinite effective size); p. 439 (no migration: infinite effective size). Read in
  the scanned published version at Europe PMC, PMC1207958.
