# Equilibrium correlation of gene frequencies in the one-dimensional stepping-stone model

Let $m_1 > 0$ and $m_\infty > 0$ with $m_1 + m_\infty \le 1$, and put $\alpha = 1 - m_1 - m_\infty$ and
$\beta = m_1/2$. Let

$$R_1 = \sqrt{(1 + \alpha)^2 - (2\beta)^2}, \qquad R_2 = \sqrt{(1 - \alpha)^2 - (2\beta)^2},$$

$$\lambda_2 = \frac{1}{2\beta}\bigl\{(1 - \alpha) - R_2\bigr\}, \qquad
\lambda_4 = \frac{-1}{2\beta}\bigl\{(1 + \alpha) - R_1\bigr\},$$

so that $1 > \lambda_2 > 0$ and $-1 < \lambda_4 < 0$. Suppose that a real sequence $(r_k)_{k \ge 0}$ with
$r_0 = 1$ and $r_k \to 0$ as $k \to \infty$ satisfies the equilibrium equations of the one-dimensional
stepping-stone model of Kimura and Weiss for the correlations $r_k$ between the gene frequencies of two colonies
$k$ steps apart:

$$(\alpha^2 + 2\beta^2 - 1)r_k + 2\alpha\beta(r_{k+1} + r_{k-1}) + \beta^2(r_{k+2} + r_{k-2}) = 0
\qquad (k \ge 2),$$

$$(\alpha^2 + 2\beta^2 - 1)r_1 + 2\alpha\beta(r_2 + 1) + \beta^2(r_3 + r_1) = 0.$$

Then for every $k \ge 0$

$$r_k = C_2\lambda_2^k + C_4\lambda_4^k, \qquad C_2 = \frac{R_1}{R_1 + R_2}, \quad C_4 = \frac{R_2}{R_1 + R_2}.$$

If moreover $N_e > 0$, $0 \le \bar p \le 1$, and a real number $V_p$ satisfies the equilibrium equation for the
variance of the gene frequency among colonies,

$$V_p\Bigl\{1 - \alpha^2 - 4\alpha\beta r_1 - 2\beta^2(1 + r_2) + \frac{1}{2N_e}\Bigr\} = \frac{\bar p(1 - \bar p)}{2N_e},$$

then

$$V_p = \frac{\bar p(1 - \bar p)}{1 + 2N_eC_0}, \qquad C_0 = \frac{2R_1R_2}{R_1 + R_2}.$$

## Proof depends on

- [Closed form for linear recurrences with distinct characteristic roots](../../../../Algebra/algebraic-identities/binet-formulas-for-linear-recurrences/exists-unique-eq-sum-pow-of-injective.md)

## Remarks

In the model of Kimura and Weiss the colonies sit at the integers, and the frequency $p_i$ of an allele $A$ in
colony $i$ changes in one generation to
$p_i' = (1 - m_1 - m_\infty)p_i + \frac{m_1}{2}(p_{i-1} + p_{i+1}) + m_\infty\bar p + \xi_i$. Here $m_1$ is "the
rate of migration per generation to neighboring colonies such that $m_1/2$ is the proportion of individuals
exchanged each generation between a pair of adjacent colonies", $m_\infty$ is "the rate of long range dispersal per
generation, namely the rate by which a colony exchanges individuals in each generation with a random sample taken
from the entire population", in which the frequency of $A$ is $\bar p$, and the change $\xi_i$ by random sampling
of gametes in a colony of effective size $N_e$ has mean $0$ and variance $p_i(1 - p_i)/(2N_e)$ (Kimura and Weiss,
p. 562, (1.1)). The effect of long range dispersal is formally
equivalent to mutation: with mutation rates $\mu$ from $A$ to $A'$ and $\nu$ back, $m_\infty$ is replaced by
$\mu + \nu + m_\infty$ and $m_\infty\bar p$ by $\nu + m_\infty\bar p$ (p. 562). Kimura and Weiss derive the
equation for the variance $V_p$ of the gene frequency among colonies, (1.3), and the equations for the
correlations, (1.4) for $k \ge 1$, in which $r_{-1}$ is replaced by $r_1$ at $k = 1$ to give (1.5), from the
expectations of the squares and the products of the deviations of the gene frequencies from their mean at
equilibrium (p. 563). The hypotheses $m_1 > 0$, $m_\infty > 0$ and $m_1 + m_\infty \le 1$ are added, as Kimura
and Weiss state none of them: the roots (1.6) have $2\beta = m_1$ in a denominator, Kimura and Weiss state
$1 > \lambda_2 > 0$ and $-1 < \lambda_4 < 0$ (p. 564), and $m_1 + m_\infty \le 1$ is at most implicit in (1.1),
where $1 - m_1 - m_\infty$ weights $p_i$ (p. 562). The Expansion gives the reasons each is needed.

Substituting $r_k = \lambda^k$ in (1.4) gives a fourth-order equation in $\lambda$ with the four roots (1.6), of
which $\lambda_1 > 1$ and $\lambda_3 < -1$ are the other two (pp. 563–564). For $m_1 \gg m_\infty$, Kimura and Weiss give
the approximations $R_1 \approx 2\sqrt{1 - m_1}$, $R_2 \approx \sqrt{2m_1m_\infty}$,
$V_p \approx \bar p(1 - \bar p)/(1 + 4N_e\sqrt{2m_1m_\infty})$ (1.12) and $r(k) \approx e^{-\sqrt{2m_\infty/m_1}\,k}$ (1.13),
"with sufficient accuracy" (p. 565); in their summary, the correlation decreases approximately exponentially with
distance, $r(\rho) \propto e^{-A\rho}$ with $A = \sqrt{2m_\infty/m_1}$ (p. 575). They note that the correlation of
gene frequencies does not depend on the number of individuals, while the variance $V_p$ does (p. 571).

For the probability of identity by descent in the same nearest-neighbour geometry, see
[identity by descent in the one-dimensional stepping-stone model](one-dimensional-stepping-stone-identity-by-descent.md);
for the general formulation by the motion of ancestral lineages, see
[isolation by distance](../../../coalescent-theory/structured-and-spatial-coalescents/structured-coalescent/isolation-by-distance.md).

## Proof sketch

The sketch follows Kimura and Weiss (pp. 563–564). The solution of (1.4) is $r_k = \sum_{i=1}^4 C_i\lambda_i^k$ (1.7).
Since $|\lambda_1| > 1$ and $|\lambda_3| > 1$, $r_k \to 0$ forces $C_1 = C_3 = 0$; then $r_0 = 1$ and (1.5)
determine $C_2$ and $C_4$, (1.8), which gives $r(k) = C_2\lambda_2^k + C_4\lambda_4^k$ (1.9). Substituting $r_1$ and
$r_2$ into (1.3) gives (1.10).

## Expansion

The following are derived here, not stated in the sources.

- The characteristic polynomial of (1.4) factors as
  $\beta^2\lambda^4 + 2\alpha\beta\lambda^3 + (\alpha^2 + 2\beta^2 - 1)\lambda^2 + 2\alpha\beta\lambda + \beta^2
  = \bigl(\beta\lambda^2 - (1 - \alpha)\lambda + \beta\bigr)\bigl(\beta\lambda^2 + (1 + \alpha)\lambda + \beta\bigr)$,
  so $\lambda_1\lambda_2 = 1$ and $\lambda_3\lambda_4 = 1$. Under the hypotheses, $1 - \alpha = m_1 + m_\infty > m_1 = 2\beta$,
  so $R_2 > 0$ and $1 > \lambda_2 > 0$; and $m_1 < 1$, so $1 + \alpha = 2 - m_1 - m_\infty > m_1 = 2\beta$, so
  $R_1 > 0$ and $-1 < \lambda_4 < 0$. The four roots are therefore distinct, and (1.4) for $k \ge 2$ is a linear
  recurrence of order $4$ for $(r_k)_{k \ge 0}$, with leading coefficient $\beta^2 \ne 0$.
- The added hypotheses are needed as follows. $\lambda_2$ and $\lambda_4$ divide by $\beta = m_1/2$, so $m_1 > 0$. The bound
  $m_1 + m_\infty \le 1$, with $m_\infty > 0$, gives $m_1 < 1$, hence $2m_1 + m_\infty < 2$, which is what the first
  item uses for $R_1 > 0$ and $-1 < \lambda_4 < 0$. For $m_\infty = 0$ (and $0 < m_1 < 1$), $R_2 = 0$ and
  $\lambda_2 = 1$, so the clause $1 > \lambda_2$ fails and $C_2\lambda_2^k + C_4\lambda_4^k = 1$ for every $k$; then
  $1$ is a double root of the characteristic polynomial and $|\lambda_3| > 1$, so the only solution of (1.4) with
  $r_0 = 1$ and $r_k \to 0$ is $\lambda_4^k$. Extended to all integers $k$, $\lambda_4^k$ satisfies (1.4) at $k = 1$,
  so the left side of (1.5) at $r_k = \lambda_4^k$ is $\beta^2(\lambda_4 - \lambda_4^{-1}) = \beta^2(\lambda_4 - \lambda_3)
  = \beta R_1 = m_1\sqrt{1 - m_1} > 0$, and no sequence then satisfies the hypotheses.
- Numerically, for $(m_1, m_\infty)$ = (0.1, 0.00004), (0.1, 0.01), (0.5, 0.3), (0.9, 0.1), (0.01, 0.002),
  (0.6, 0.4) and (0.999, 0.001), the sequence $C_2\lambda_2^k + C_4\lambda_4^k$ satisfies (1.5) and (1.4) for
  $2 \le k < 40$ to within $10^{-15}$, and $1 - \alpha^2 - 4\alpha\beta r_1 - 2\beta^2(1 + r_2)$ agrees with $C_0$ to
  within $10^{-15}$, which is the step from (1.3) to (1.10).

## Sources

- M. Kimura and G. H. Weiss, "The stepping stone model of population structure and the decrease of genetic
  correlation with distance", *Genetics* 49 (1964), 561–576, <https://doi.org/10.1093/genetics/49.4.561>:
  p. 562, the model (1.1) and the replacement of $m_\infty$ under mutation; p. 563, the equilibrium equations
  (1.3)–(1.5); p. 564, the roots (1.6) with $\lambda_1 > 1$, $1 > \lambda_2 > 0$, $\lambda_3 < -1$,
  $-1 < \lambda_4 < 0$, the solution (1.7)–(1.9) and the variance (1.10) with $C_0 = 2R_1R_2/(R_1 + R_2)$; p. 565,
  the approximations (1.12) and (1.13); p. 571, the independence of the correlation from the number of
  individuals; p. 575, the summary.
