# Effective size of the finite island model

In the [finite island model](identity-recursion-of-the-finite-island-model.md) with $d \ge 2$ demes of
$N \ge 1$ diploid individuals and migration rate $m$, $0 \le m \le (d - 1)/d$, let

$$\bar F(t) = \frac{1}{d} F_0(t) + \Bigl(1 - \frac{1}{d}\Bigr) F_1(t), \qquad
F_{ST}(t) = \frac{F_0(t) - \bar F(t)}{1 - \bar F(t)}$$

be the mean identity by descent of two distinct gene copies, each taken from a uniformly chosen deme, and the
correlation of identity within demes. Let $\lambda$ be the leading eigenvalue of the matrix $G$ of that
recursion written in Whitlock and Barton's form $1 - F(t + 1) = G\,(1 - F(t))$, for $F = (F_0, F_1)$. If
$m > 0$, then as $t \to \infty$

$$\frac{F_k(t + 1) - F_k(t)}{1 - F_k(t)} \to 1 - \lambda \quad (k = 0, 1), \qquad
\frac{\bar F(t + 1) - \bar F(t)}{1 - \bar F(t)} \to 1 - \lambda,$$

and $F_{ST}(t)$ converges to a limit $F_{ST}^{\infty}$ with

$$1 - \lambda = \frac{1 - F_{ST}^{\infty}}{2dN},$$

so that the [eigenvalue effective size](../effective-population-size/effective-population-size-definitions.md)
$N_e$, which Whitlock and Barton define through $\lambda = 1 - 1/(2N_e)$, is $dN/(1 - F_{ST}^{\infty})$. If
$m = 0$, so that there is no migration, $(\bar F(t + 1) - \bar F(t))/(1 - \bar F(t)) \to 0$, and the
effective size defined by
$\Delta\bar F = (1 - \bar F)/(2N_e)$, Whitlock and Barton's (2), is ultimately infinite.

## Remarks

Whitlock and Barton's (9), the effective size that one generation's increase (7) of the mean identity (5)
gives through their (2), may vary in the short term and converges to a steady value; for the island model with
constant deme size it is $\bar N n/(1 - F_{ST})$, as Wright (1939) had it, as they cite it (p. 431). For the
ultimate contributions of demes, their (12), they assume a migration matrix that is neither reducible nor
periodic, in which some individuals stay in their deme (p. 432). For the equilibrium identity within a deme
that receives migrants from an infinite pool, see the
[equilibrium $F_{ST}$ of Wright's island model](island-equilibrium.md).

## Proof sketch

Whitlock and Barton substitute the recursion (3) into the mean identity (5), which gives its value (6) after
one generation and its increase (7); with every deme keeping its size, (8) and (9) give the effective size of
one generation's change in terms of the correlations of identity, which for the island model is
$\bar N n/(1 - F_{ST})$ (pp. 430–431). With a fixed matrix $G$, the identities converge to
$1 - y_{ij}\lambda_1^t$, with $y$ the leading eigenvector of $G$, so that each rate
$(F_{ij,t+1} - F_{ij,t})/(1 - F_{ij,t})$ converges to $1 - \lambda_1$ (pp. 428–429; Appendix, (A1)). A
reducible migration matrix gives a rate of loss that is ultimately zero (p. 432).

## Expansion

The following is derived here and is not stated in this form by the source.

- With the notation of the recursion page's expansion, $G = A$. Summing the recursion with weights $1/d$ and
  $1 - 1/d$, and using $s_0 + (d - 1) s_1 = 1$, gives $\bar F(t + 1) = \bar F(t) + (1 - F_0(t))/(2dN)$.
  Since $1 - F_0(t) = (1 - \bar F(t))(1 - F_{ST}(t))$ and $1 - \bar F(t) > 0$, for every $t$
  $(\bar F(t + 1) - \bar F(t))/(1 - \bar F(t)) = (1 - F_{ST}(t))/(2dN)$, which is Whitlock and Barton's (7)–(9)
  for this model.
- For $0 < m \le (d - 1)/d$ every entry of $A$ is positive, so by the
  [Perron–Frobenius theorem](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
  $\lambda$ is a simple eigenvalue larger than the modulus of the other, with an eigenvector $y$ of positive
  entries, and $(h_0(t), h_1(t)) = A^t (1, 1)^{\top} = c\lambda^t y + o(\lambda^t)$ with $c > 0$. Hence the
  three ratios converge to $1 - \lambda$, and $F_{ST}(t) \to 1 - y_0/(y_0/d + (1 - 1/d) y_1)$, which is
  below $1$.
- Whitlock and Barton do not state $\lambda < 1$ separately. It follows from the row sums of $A$,
  $1 - s_0/(2N)$ and $1 - s_1/(2N)$, which are below $1$ when $m > 0$; so $N_e$ is finite and positive.
- When $m = (d - 1)/d$, $F_0 = F_1$ by the recursion page's expansion, so $F_{ST}(t) = 0$ for every $t$,
  $\lambda = 1 - 1/(2dN)$ and $N_e = dN$.
- When $m = 0$, $s_0 = 1$ and $s_1 = 0$, so $A = \operatorname{diag}(1 - 1/(2N), 1)$, whose largest
  eigenvalue is $1$; $F_1(t) = 0$ for every $t$ while $F_0(t) \to 1$, and the ratio
  $(1 - F_0(t))/(2dN(1 - \bar F(t)))$ tends to $0$.
- With the recursion extended to $(d - 1)/d < m \le 1$, as in the recursion page's expansion, $A$ is still
  positive for $(d - 1)/d < m < 1$, and for $m = 1$ when $d \ge 3$, so the same argument applies there. At
  $m = 1$ with $d = 2$ the migration matrix is periodic, every gene copy changes deme, and $F_1(t) = 0$ for
  every $t$, as at $m = 0$.

## Depends on

- [Identity-by-descent recursion of the finite island model](identity-recursion-of-the-finite-island-model.md)
- [Inbreeding, variance and eigenvalue effective population sizes](../effective-population-size/effective-population-size-definitions.md)

## Proof depends on

- [Identity-by-descent recursion of the finite island model](identity-recursion-of-the-finite-island-model.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Sources

- M. C. Whitlock and N. H. Barton, "The effective size of a subdivided population", *Genetics* 146 (1997),
  427–441, <https://doi.org/10.1093/genetics/146.1.427>: pp. 428–429, equation (1) and Appendix, (A1), p. 441
  (the effective size defined through the leading eigenvalue $\lambda_1 = 1 - 1/(2N_e)$ of a fixed matrix $G$
  of identity recursions; identities converge to $1 - y_{ij}\lambda_1^t$ and the rate
  $(F_{ij,t+1} - F_{ij,t})/(1 - F_{ij,t})$ converges to $1 - \lambda_1$ for every $i, j$); p. 429, (2)
  (effective size from $\Delta\bar F$, its asymptotic value defining the effective size); p. 430 (classifying
  identities so as to give a fixed recursion); pp. 430–431, (3)–(9) (the mean identity, its one-generation
  increase, and the effective size $\bar N n/(1 - F_{ST})$ of the island model with constant deme size, which
  converges to a steady value); p. 432 (the migration matrix neither reducible nor periodic; a reducible one
  gives a rate of loss that is ultimately zero and an infinite effective size); p. 439 (no migration: infinite
  effective size). Read in the scanned published version at Europe PMC, PMC1207958.
