# Uniform response for finite strongly Rayleigh laws

Let $\mu$ be a strongly Rayleigh law on $\{0,1\}^F$ for a finite nonempty set $F$. Denote by $m_i(h)$ and $C_{ij}(h)$ the mean and covariance under the probability law obtained by weighting $\mu(x)$ by $e^{\sum_jh_jx_j}$ and normalizing. Then for each $h\in\mathbb R^F$ and $i\in F$,

$$
\sum_{j\in F}|C_{ij}(h)|\le 2m_i(h)(1-m_i(h))\le\tfrac12.
$$

If $h,h'\in\mathbb R^F$ and $D\ge0$ satisfy $|h_j-h'_j|\le D$ for every $j$, then $|m_i(h)-m_i(h')|\le D/2$.

## Depends on

- [Strongly Rayleigh generating polynomials and determinantal cylinder laws](binary-law-generating-models.md): the finite strongly Rayleigh condition.

## Proof depends on

- [Covariance derivative of a finite exponential tilt](finite-external-field-response.md): the derivative along the segment of fields.
- [Conditional covering for finite strongly Rayleigh laws](strongly-rayleigh-conditional-covering.md): the bound on the sum of conditional-mean differences.

## Proof

If $G$ is the generating polynomial for $\mu$, the tilted generating polynomial is $G((e^{h_j}z_j)_j)/G((e^{h_j})_j)$. The denominator is positive, and multiplying each complex coordinate by a positive real number preserves its upper half-plane. Thus the tilt remains strongly Rayleigh.

Fix $i$ and write $p=m_i(h)$. If $p$ is $0$ or $1$, then $X_i$ is constant under the tilted law and all its covariances vanish. Otherwise for $j\ne i$,

$$
C_{ij}(h)=p(1-p)\bigl(\mathbb E_h[X_j\mid X_i=1]-\mathbb E_h[X_j\mid X_i=0]\bigr).
$$

Conditional covering gives differences of a single sign and bounds the sum of their absolute values by one. Hence the off-diagonal absolute covariances sum to at most $p(1-p)$. The diagonal covariance is $p(1-p)$, which is at most $1/4$.

For the last inequality, set $h_s=h+s(h'-h)$ for $s\in[0,1]$. The finite-tilt derivative and the chain rule give

$$
\left|\frac{d}{ds}m_i(h_s)\right|
=\left|\sum_j(h'_j-h_j)C_{ij}(h_s)\right|
\le D\sum_j|C_{ij}(h_s)|\le D/2.
$$

Integrate over $s\in[0,1]$.

## Sources

- [`finite_strongly_rayleigh_response`, second and third conjuncts](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.lean#L132) gives the target statement. The proof here uses the stochastic covering result of Pemantle–Peres, not the comparator's proof placeholder.
- [Scope of the companion formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/231.md) and [*The free uniform spanning forest is a factor of IID*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026.pdf) give the broader context for the comparator.
