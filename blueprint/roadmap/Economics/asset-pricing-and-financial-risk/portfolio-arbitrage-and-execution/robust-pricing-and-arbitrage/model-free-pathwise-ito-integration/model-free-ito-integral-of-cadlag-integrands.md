# Model free Itô integral of càdlàg adapted integrands

For the [superhedging outer measure on price paths](superhedging-outer-measure-on-price-paths.md), let $F$ be an adapted process with values in $\mathbb R^d$ and càdlàg paths. There is a process $\int F\,dS$, defined up to agreement for typical price paths, such that $d_{\mathrm{loc}}(F^n \cdot S, \int F\,dS) \to 0$ for every sequence of step functions $F^n$ with $d_\infty(F^n, F) \to 0$. The integral is continuous in time for typical price paths and has an adapted representative, possibly taking the values $\pm\infty$; the map $F \mapsto \int F\,dS$ is linear and satisfies

$$d_{\mathrm{loc}}(\int F\,dS, \int G\,dS) \lesssim d_\infty(F, G)^{1/2 - \varepsilon}$$

for all $\varepsilon > 0$, and the bound of the model free Itô isometry holds with $\int F\,dS$ in place of $F \cdot S$.

## Depends on

- [Superhedging outer measure on price paths](superhedging-outer-measure-on-price-paths.md)

## Proof depends on

- [Model free Itô isometry for step functions](model-free-ito-isometry-for-step-functions.md)

## Proof route

The isometry bound with $a = d_c(F, G)^{1/2}$ and $b = \sqrt d\,|\log a|$ gives

$$d_c(F \cdot S, G \cdot S) \lesssim (1 + \sqrt c)\,d_c(F, G)^{1/2 - \varepsilon}$$

for step functions, hence the Hölder bound in $d_{\mathrm{loc}}$. An adapted càdlàg $F$ is a uniform limit of step functions, so their integrals form a Cauchy sequence, and the limit exists because the space of processes up to agreement for typical price paths is complete under these distances, by the same subsequence argument as for convergence in probability.

## Sources

- N. Perkowski and D. J. Prömel, "Pathwise stochastic integrals for model free finance", *Bernoulli* 22(4):2486–2520, 2016, <https://doi.org/10.3150/15-BEJ735>, read from the ISI/BS electronic reprint arXiv:1311.6187v4, which differs from the original only in pagination and typographic detail: Section 2.4, Lemma 2.11; Section 3, (4), Definition 3.1 and Theorem 3.5 with its proof.
