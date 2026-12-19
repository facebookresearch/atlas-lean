# Maiorov-Pinkus universal approximation with a fixed number of neurons

A single fixed two-hidden-layer architecture with a suitably constructed smooth sigmoidal activation approximates every continuous function on the cube to any accuracy, so the number of neurons need not grow with the accuracy.

**Theorem (Maiorov–Pinkus).** Let $d \ge 1$. There exists an activation $\sigma : \mathbb{R} \to \mathbb{R}$ that is real analytic, strictly increasing and sigmoidal, meaning $\lim_{t \to -\infty} \sigma(t) = 0$ and $\lim_{t \to +\infty} \sigma(t) = 1$, with the following property. For every continuous $f : [0,1]^d \to \mathbb{R}$ and every $\varepsilon > 0$ there are real numbers $d_i, c_{ij}, \theta_{ij}, \gamma_i$ and vectors $w_{ij} \in \mathbb{R}^d$ ($1 \le i \le 6d+3$, $1 \le j \le 3d$) such that

$$
N(x) = \sum_{i=1}^{6d+3} d_i \, \sigma\Bigl( \sum_{j=1}^{3d} c_{ij} \, \sigma\bigl( \langle w_{ij}, x \rangle + \theta_{ij} \bigr) + \gamma_i \Bigr)
$$

satisfies $\sup_{x \in [0,1]^d} |f(x) - N(x)| < \varepsilon$.

As a network, $N$ has a second hidden layer of $6d + 3$ units, the $i$-th of which reads its own block of $3d$ first-layer units $\sigma(\langle w_{ij}, x \rangle + \theta_{ij})$, $1 \le j \le 3d$; so the first hidden layer has $3d(6d+3)$ units and the second has $6d + 3$. These numbers depend only on $d$; only the parameters depend on $f$ and $\varepsilon$.

## Expansion

The proof combines three ingredients that become separate pages: a single-variable activation built from a dense sequence of polynomials with rational coefficients, so that finitely many translates and dilates approximate every continuous function on an interval uniformly; the Kolmogorov–Arnold superposition representation of a continuous function on the cube with $2d + 1$ outer and $d(2d + 1)$ inner univariate functions; and the estimate that substitutes the univariate approximants into the superposition with controlled error. The block structure above, with a separate group of first-layer units for each second-layer unit, comes from that substitution. Analyticity and monotonicity of the activation are a separate construction step.

## Depends on

- [Cybenko's universal approximation theorem](../universal-approximation-and-barron-theory/cybenko-universal-approximation-theorem.md)

## Proof depends on

- [Cybenko's universal approximation theorem](../universal-approximation-and-barron-theory/cybenko-universal-approximation-theorem.md)

## Sources

- V. Maiorov and A. Pinkus, *Lower bounds for approximation by MLP neural networks*, Neurocomputing 25(1-3), 81-91, 1999, main approximation theorem (6d+3 second-layer units, each reading its own 3d first-layer units). <https://doi.org/10.1016/S0925-2312(98)00111-8>
