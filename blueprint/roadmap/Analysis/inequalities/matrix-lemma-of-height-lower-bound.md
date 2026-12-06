# Autissier's simplified matrix lemma from his Théorème 1.1

**Autissier's simplified matrix lemma from his Théorème 1.1** (real form). Let $g \ge 1$ be
an integer, $\varepsilon \in \mathopen]0, 1\mathclose[$, $(\rho_\sigma)_\sigma$ a finite nonempty
family of positive real numbers indexed by $n$ elements, $h$ a real number, and put
$\rho'_\sigma = \min(\rho_\sigma, \sqrt{\pi/(3g)})$ and $\kappa = \sqrt{3/(2\pi^3 e)}$. If

$$h \ge \frac{1}{n} \sum_\sigma \Bigl(\frac{\pi}{6 {\rho'_\sigma}^2} +
g \log\bigl(\kappa\, \rho'_\sigma \sqrt g\bigr)\Bigr),$$

then

$$h + \frac{g}{2} \log \frac{2 \pi^2}{\varepsilon} \ge
\frac{1}{n} \sum_\sigma \frac{(1 - \varepsilon) \pi}{6 \rho_\sigma^2}.$$

For a principally polarized abelian variety $(A, L)$ of dimension $g$ over a number field $K$,
with $n = [K : \mathbb{Q}]$, $\rho_\sigma = \rho(A_\sigma, L_\sigma)$ and $h = h_{Fa}(A)$, the
hypothesis is Autissier's Théorème 1.1 and the conclusion is his Corollaire 1.4.

The proof sums the bound of `Autissier.matrixLemma_inequality` over the embeddings. With
$\varepsilon = 1/8$, the constants $(1 - \varepsilon) \pi$ and
$\log(2 \pi^2 / \varepsilon)$ are those bounded in `GaudronRemond.eightPeriods_constant_le_exp`.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1), <https://arxiv.org/abs/1104.5644v1>: the constant $\kappa$ and Théorème 1.1, p. 1; Corollaire 1.4 and its proof, p. 2.
