# Weighted logarithmic energy and equilibrium measure

For an admissible external field $V$ on a closed set $\Sigma_0 \subseteq \mathbb{C}$ (in particular $\Sigma_0 = \mathbb{R}$ or $\mathbb{C}$), the weighted logarithmic energy functional is $I_V(\mu) = \iint \log|x - y|^{-1}\, d\mu(x)\, d\mu(y) + \int V(x)\, d\mu(x)$ on $\mathcal{P}(\Sigma_0)$, and its minimizer is the equilibrium measure $\mu_V$.

Let $\Sigma_0 \subseteq \mathbb{C}$ be a closed set of positive logarithmic capacity (for one-dimensional $\beta$-ensembles, $\Sigma_0 = \mathbb{R}$; for two-dimensional Coulomb gases, $\Sigma_0 = \mathbb{C}$). A lower semicontinuous function $V : \Sigma_0 \to (-\infty, \infty]$ is an **admissible external field** if:

1. $\{x \in \Sigma_0 : V(x) < \infty\}$ has positive logarithmic capacity; and
2. when $\Sigma_0$ is unbounded, $\lim_{|x| \to \infty,\; x \in \Sigma_0} \bigl(V(x) - 2 \log |x|\bigr) = +\infty$.

For any Borel probability measure $\mu \in \mathcal{P}(\Sigma_0)$, the **weighted logarithmic energy** is

$$
I_V(\mu) := \iint_{\Sigma_0 \times \Sigma_0} \left(\log \frac{1}{|x - y|} + \frac{V(x) + V(y)}{2}\right) d\mu(x)\, d\mu(y) \in (-\infty, \infty],
$$

where the symmetrized integrand $\log|x - y|^{-1} + \frac{1}{2}(V(x) + V(y))$ is bounded below on $\Sigma_0 \times \Sigma_0$ by admissibility, so the integral is unconditionally well-defined without $\infty - \infty$ ambiguity (and reduces to $\iint \log|x - y|^{-1}\, d\mu(x)\, d\mu(y) + \int V\, d\mu$ whenever $\int V\, d\mu < \infty$). A probability measure $\mu_V \in \mathcal{P}(\Sigma_0)$ attaining $I_V(\mu_V) = \inf_{\mu \in \mathcal{P}(\Sigma_0)} I_V(\mu)$ is called the **equilibrium measure** associated with $V$.

## Expansion

Statement prerequisites:

- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)
- [The Ben Arous–Guionnet rate function](../../../large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-rate.md)

Proof prerequisites:

- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)
- [The Ben Arous–Guionnet rate function](../../../large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-rate.md)

## Sources

- E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Grundlehren der mathematischen Wissenschaften 316, Springer (1997), [Springer](https://doi.org/10.1007/978-3-662-03329-6), Chapter I, Section I.1, Definition 1.1 and equation (1.4) (with $Q = V/2$ so $2Q = V$).
- S. Serfaty, *Coulomb Gases and Ginzburg–Landau Vortices*, Zurich Lectures in Advanced Mathematics, European Mathematical Society (2015), [EMS](https://doi.org/10.4171/152), Chapter 2, Section 2.1.
