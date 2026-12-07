# Reaction–diffusion model of a gene drive with demographic feedback

Let $n_D(t, x)$ and $n_O(t, x)$ be the densities of drive and wild-type individuals on $x \in \mathbb{R}$, with fitness cost $s \in (0, 1)$ of the drive, constant death rate $1$ and wild-type per-capita birth rate $r(1 - n) + 1$, where $n = n_D + n_O$ and $r > 0$ is the wild-type intrinsic growth rate. The model is

$$\partial_t n_D - \Delta n_D = n_D \Bigl[(1 - s)\Bigl(1 + \frac{n_O}{n_D + n_O}\Bigr)\bigl(r(1 - n_D - n_O) + 1\bigr) - 1\Bigr],$$

$$\partial_t n_O - \Delta n_O = n_O \Bigl[\frac{n_O}{n_D + n_O}\bigl(r(1 - n_D - n_O) + 1\bigr) - 1\Bigr].$$

In the drive frequency $p = n_D / n$ and total density $n$ it reads

$$\partial_t p - \Delta p - 2 \nabla \log n \cdot \nabla p = \bigl(r(1 - n) + 1\bigr)\, s\, p (1 - p) \Bigl(p - \frac{2s - 1}{s}\Bigr),$$

$$\partial_t n - \Delta n = n \Bigl[\bigl(1 - s + s(1 - p)^2\bigr)\bigl(r(1 - n) + 1\bigr) - 1\Bigr].$$

At $p = 1$ the population converges to $\max\{0, 1 - s / (r(1 - s))\}$ from every positive initial density, so the drive eradicates the population when $r < s / (1 - s)$; the frequency dynamics are bistable with threshold $(2s - 1)/s$ when $s > 1/2$.

## Expansion

The source introduces the frequency form with: "Defining $n(t, x) = n_D(t, x) + n_O(t, x)$ the total population density and $p(t, x) = \frac{n_D(t, x)}{n(t, x)}$ the proportion of allele $D$, we find that the equivalent system satisfied by $(p, n)$ is" its System (3), with general birth and death rates (Section 1.3); its Section 1.6 takes "$D(n) = 1$, $B(n) = r(1 - n) + 1$". The density feedback multiplies the selection term by the wild-type birth rate $r(1 - n) + 1$, as in the source's System (10), whose frequency equation has the right-hand side $(r(1-n)+1)sp(1-p)\left(p - \frac{2s-1}{s}\right)$.

Statement prerequisites:

None; this page states the reaction-diffusion model directly.

## Sources

- L. Girardin and F. Débarre, *Demographic feedbacks can hamper the spatial spread of a gene drive*, J. Math. Biol. 83(6–7) (2021), 67, <https://doi.org/10.1007/s00285-021-01702-2>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2101.11255v2.
- L. Girardin and F. Débarre, *Demographic feedbacks can hamper the spatial spread of a gene drive*, preprint arXiv:2101.11255v2 (2021), Section 1.3, System (3) and the release threshold $\theta = \frac{2s-1}{s}$; Section 1.6, Systems (9) and (10), the eradication condition $r \lt \frac{s}{1-s}$ and, in Section 1.6.1, the steady state $\bigl(\max(0, 1 - \frac{s}{r(1-s)}), 0\bigr)$, <https://arxiv.org/abs/2101.11255v2>.
