# Continuum determinantal point process

A simple point process $\Xi$ on a locally compact Polish space $E$ with reference Radon measure $\mu$ is determinantal with correlation kernel $K : E \times E \to \mathbb{C}$ if its $k$-point correlation functions equal $\det[K(x_i, x_j)]_{i,j=1}^k$.

Let $E$ be a locally compact Polish space equipped with a Radon measure $\mu$, and let $K : E \times E \to \mathbb{C}$ be a measurable kernel. A simple point process $\Xi$ on $E$ is a **determinantal point process** with kernel $K$ and reference measure $\mu$ if for every integer $k \ge 1$ and every measurable nonnegative function $f : E^k \to [0, \infty]$, the $k$-th factorial moment satisfies

$$
\mathbb{E}\left[\sum_{x_1, \dots, x_k \in \Xi \text{ distinct}} f(x_1, \dots, x_k)\right] = \int_{E^k} f(x_1, \dots, x_k)\, \det\bigl[K(x_i, x_j)\bigr]_{i,j=1}^k\, d\mu(x_1) \cdots d\mu(x_k).
$$

By the Macchi–Soshnikov existence theorem, if the integral operator $\mathcal{K}$ on $L^2(E, \mu)$ with kernel $K$ is Hermitian, locally trace-class, and satisfies $0 \le \mathcal{K} \le I$, then a unique determinantal point process with kernel $K$ exists.

## Depends on

- [Finite positive-contraction determinantal laws are strongly Rayleigh](../determinantal-and-rayleigh-laws/finite-positive-contraction-law.md)
- [A unique determinantal law for a countable positive-contraction kernel](../determinantal-and-rayleigh-laws/countable-positive-contraction-law.md)

## Proof depends on

- [Finite positive-contraction determinantal laws are strongly Rayleigh](../determinantal-and-rayleigh-laws/finite-positive-contraction-law.md)
- [A unique determinantal law for a countable positive-contraction kernel](../determinantal-and-rayleigh-laws/countable-positive-contraction-law.md)

## Sources

- J. B. Hough, M. Krishnapur, Y. Peres, and B. Virág, *Zeros of Gaussian Analytic Functions and Determinantal Point Processes*, University Lecture Series 51, American Mathematical Society (2009), [AMS](https://doi.org/10.1090/ulect/051), Chapter 4, Section 4.2, Definition 4.2.1 and Theorem 4.5.5.
- A. Soshnikov, *Determinantal random point fields*, Russian Math. Surveys 55 (2000), 923–975, Theorem 3, [DOI](https://doi.org/10.1070/RM2000v055n05ABEH000321).
