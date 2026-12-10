# Mean identity for multitype Galton–Watson processes

Let $K \ge 1$ types be given and, for each type $i$, an offspring law on $\mathbb N^K$ with finite mean vector $M_{i\cdot}$, so that the mean matrix
$M = (M_{ij})$ records the expected number of type-$j$ children of a type-$i$ individual. In the multitype Galton–Watson process each
individual of generation $n$ reproduces independently with the offspring law of its type, and $Z_{n+1} \in \mathbb N^K$ counts the children by type.
Then for every integrable initial population $Z_0$ (deterministic, random, or zero)

$$\mathbb E[Z_n \mid Z_0] = Z_0\, M^n \qquad (n \ge 0),$$

because $\mathbb E[Z_{n+1} \mid Z_0, \dots, Z_n] = Z_n M$ by summing the conditional means of the independent offspring vectors. For $K = 1$ and $Z_0 = 1$ it
gives $\mathbb E Z_n = m^n$ for the [mean offspring number](mean.md) $m$. For $Z_0 = 0$ it is the trivial $Z_n = 0$. For two islands whose individuals have
$\mathrm{Poisson}(m(1 - \mu))$ children on their own island and, independently, $\mathrm{Poisson}(m\mu)$ on the other, $M = m\begin{pmatrix} 1 - \mu & \mu \\ \mu & 1 - \mu \end{pmatrix}$ and
$Z_0 = (1, 0)$ give $\mathbb E Z_n = \frac{m^n}{2}\bigl(1 + (1 - 2\mu)^n,\ 1 - (1 - 2\mu)^n\bigr)$.

## Depends on

- [Mean offspring number](mean.md)

## Expansion

For the first-moment proof, let $\mathcal F_n$ be the history through generation $n$: it includes $Z_0,\dots,Z_n$ and the types of the current parents, but not their offspring vectors. A random $Z_0$ may be drawn first. Conditional on $\mathcal F_n$, each current parent has the offspring law for its type, and the offspring vectors are independent across parents. The coordinates of a single offspring vector need not be independent.

To obtain the type-$j$ count, each of the $Z_{n,i}$ parents of type $i$ contributes conditional mean $M_{ij}$. Summing these means gives $\mathbb E[Z_{n+1,j}\mid\mathcal F_n]=\sum_{i=1}^K Z_{n,i}M_{ij}$, with the population written as a row vector. First read this calculation for nonnegative variables. With $C=\max_i\sum_{j=1}^K M_{ij}<\infty$, the conditional expected total in generation $n+1$ is at most $C\sum_i Z_{n,i}$. Taking expectations and using the integrable start proves integrability at every generation before applying the tower property to the vector identity.

Since $Z_0$ is $\mathcal F_n$-measurable for each $n$, the tower property gives $\mathbb E[Z_{n+1}\mid Z_0]=\mathbb E[Z_n\mid Z_0]M$. At $n=0$ the conditional mean is $Z_0=Z_0M^0$, with $M^0=I_K$. Iteration gives the stated formula. No irreducibility or primitivity assumption is used in this first-moment argument.

The extinction dichotomy (for a nonzero deterministic start, a primitive mean matrix with Perron root $\rho$ and a nonsingular process,
extinction is almost sure if and only if $\rho \le 1$) needs the Perron–Frobenius theorem and the multitype generating-function fixed point;
it is a separate statement. With $Z_0 = 0$ it fails trivially, since extinction is certain whatever $\rho$ is.

## Sources

- T. E. Harris, [*Some Mathematical Models for Branching Processes*](https://digicoll.lib.berkeley.edu/nanna/record/112763/files/math_s2_article-22.pdf?withWatermark=0&withMetadata=0&registerDownload=1&version=1), *Proceedings of the Second Berkeley Symposium on Mathematical Statistics and Probability* (1951), pp. 305–328, §3, printed pp. 310–311 (reproduction by type, the mean matrix, and equation (3.2) for a fixed initial row). Equation (3.6), printed p. 313, gives the mean conditional on the current generation in a discussion with additional assumptions. The integrable random-start argument above uses the tower property under the stated reproduction law.
- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), Chapter V (background).
