# The real inequality behind the simplified matrix lemma

Let $g \ge 1$ be an integer, $\varepsilon \in \mathopen]0, 1\mathclose[$ and $\rho > 0$ real
numbers, and put

$$\rho' = \min\Bigl(\rho, \sqrt{\frac{\pi}{3g}}\Bigr), \qquad \kappa = \sqrt{\frac{3}{2 \pi^3
e}}.$$

Then

$$\frac{\pi}{6 \rho'^2} + g \log\bigl(\kappa\, \rho' \sqrt{g}\bigr) \ge \frac{(1 - \varepsilon)
\pi}{6 \rho^2} - \frac{g}{2} \log \frac{2 \pi^2}{\varepsilon}.$$

This is the computation of Autissier's proof of Corollaire 1.4, term by term (see Remarks). With
$u = \varepsilon \pi / (3 g \rho'^2)$, $g \log(\kappa \rho' \sqrt g) = \frac{g}{2} \bigl(\log \frac{3}{2
\pi^3 e} + \log(g \rho'^2)\bigr)$ and $\log(g \rho'^2) = \log \frac{\varepsilon \pi}{3} - \log u
\ge \log \frac{\varepsilon \pi}{3} + 1 - u$, so the left side is at least $\frac{(1 -
\varepsilon)\pi}{6 \rho'^2} - \frac{g}{2} \log \frac{2\pi^2}{\varepsilon}$, and $\rho' \le \rho$.

## Remarks

Autissier's proof of Corollaire 1.4 (arXiv:1104.5644v1, p. 2) reads in full: "Démonstration : À
partir du théorème 1.1, il suffit d’écrire $\ln u_\sigma \le u_\sigma - 1$ avec
$u_\sigma = \frac{\varepsilon \pi}{3 g \rho_\sigma^2}$ pour tout $\sigma \in G_K$." Here $K$ is a
number field, "Désignons par $G_K$ l’ensemble des plongements $\sigma$ de $K$ dans $\mathbb{C}$"
(p. 1), $(A; L)$ is a principally polarized abelian variety of dimension $g \ge 1$ over $K$,
$\rho(A_\sigma; L_\sigma)$ is the injectivity diameter of $(A_\sigma; L_\sigma)$ (p. 1), and
Théorème 1.1 puts "$\rho_\sigma = \min\Bigl(\rho(A_\sigma; L_\sigma); \sqrt{\frac{\pi}{3g}}\Bigr)$
pour tout $\sigma \in G_K$" (p. 1). The inequality above is that calculation at one embedding
$\sigma$, with $\rho = \rho(A_\sigma; L_\sigma)$, $\rho' = \rho_\sigma$ and $u = u_\sigma$.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: the constant $\kappa$, $G_K$, the injectivity diameter
  and Théorème 1.1, p. 1; Corollaire 1.4 and its proof, p. 2. The published version, Math. Z.
  273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
