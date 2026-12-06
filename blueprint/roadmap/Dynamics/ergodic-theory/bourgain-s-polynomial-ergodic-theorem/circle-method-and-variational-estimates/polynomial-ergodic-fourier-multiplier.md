# Fourier multiplier of a discrete polynomial ergodic average

On $\ell^2(\mathbb{Z})$, the discrete shift average along an integer polynomial $P \in \mathbb{Z}[x]$ acts as a Fourier multiplier on the circle $\mathbb{T}$ with symbol given by the normalized Weyl exponential sum $m_N^P(\theta)$.

Let $P \in \mathbb{Z}[x]$ be a polynomial of degree $d \ge 1$ with integer coefficients and positive leading coefficient, and let $N \ge 1$ be an integer. For $g \in \ell^1(\mathbb{Z}) \cap \ell^2(\mathbb{Z})$, the discrete polynomial ergodic average is

$$(\widetilde{A}_N^P g)(m) = \frac{1}{N} \sum_{n=0}^{N-1} g(m + P(n)), \qquad m \in \mathbb{Z}.$$

Using the discrete Fourier transform on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$,

$$\widehat{g}(\theta) = \sum_{m \in \mathbb{Z}} g(m) e^{-2\pi i m \theta},$$

the operator $\widetilde{A}_N^P$ acts as multiplication on the frequency side:

$$\widehat{\widetilde{A}_N^P g}(\theta) = m_N^P(\theta) \widehat{g}(\theta), \qquad m_N^P(\theta) = \frac{1}{N} \sum_{n=0}^{N-1} e^{2\pi i P(n) \theta}.$$


## Depends on

None.

## Proof depends on

None.

## Remarks

Immediate from the definition, and not stated by the cited source: the trigonometric polynomial $m_N^P$ satisfies $|m_N^P(\theta)| \le 1$ everywhere and $m_N^P(0) = 1$, as an average of $N$ unimodular terms that all equal $1$ at $\theta = 0$.

For nonnegative polynomial sequences $P(\mathbb{N}) \subseteq \mathbb{N}$, this operator specializes [Polynomial ergodic averages](../polynomial-ergodic-average.md) to the shift on $\mathbb{Z}$.

## Sources

- J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS 69 (1989), 5–41, §2, [DOI: 10.1007/bf02698838](https://doi.org/10.1007/bf02698838).
