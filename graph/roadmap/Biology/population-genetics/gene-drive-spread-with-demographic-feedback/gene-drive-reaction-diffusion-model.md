# Reaction–diffusion model of a gene drive with demographic feedback

Let $n_D(t, x)$ and $n_O(t, x)$ be the densities of drive and wild-type individuals on $x \in \mathbb{R}$, with fitness cost $s \in (0, 1)$ of the drive, constant death rate $1$ and wild-type per-capita birth rate $r(1 - n) + 1$, where $n = n_D + n_O$ and $r > 0$ is the wild-type intrinsic growth rate. The model is

$$\partial_t n_D - \Delta n_D = n_D \Bigl[(1 - s)\Bigl(1 + \frac{n_O}{n_D + n_O}\Bigr)\bigl(r(1 - n_D - n_O) + 1\bigr) - 1\Bigr],$$

$$\partial_t n_O - \Delta n_O = n_O \Bigl[\frac{n_O}{n_D + n_O}\bigl(r(1 - n_D - n_O) + 1\bigr) - 1\Bigr].$$

Wherever $n = n_D + n_O > 0$, the drive frequency $p = n_D / n$ lies in $[0, 1]$, and in $p$ and $n$ the system reads

$$\partial_t p - \Delta p - 2 \nabla \log n \cdot \nabla p = \bigl(r(1 - n) + 1\bigr)\, s\, p (1 - p) \Bigl(p - \frac{2s - 1}{s}\Bigr),$$

$$\partial_t n - \Delta n = n \Bigl[\bigl(1 - s + s(1 - p)^2\bigr)\bigl(r(1 - n) + 1\bigr) - 1\Bigr].$$

In a spatially homogeneous setting, at $p = 1$ the population density converges to $\max\{0, 1 - s / (r(1 - s))\}$ from every positive initial density (for every solution continuous on $[0, \infty)$), so the drive eradicates the population when $r < s / (1 - s)$.

The selection term per unit birth rate satisfies $p(1 - p)\bigl((1 - s)(2 - p) - (1 - p)\bigr) = s\, p (1 - p) \bigl(p - \frac{2s - 1}{s}\bigr)$ for every $p$. For $s > 1/2$, frequency selection is bistable with threshold $\frac{2s - 1}{s} \in (0, 1)$: at every density $n$ with $r(1 - n) + 1 > 0$, the reaction term $\bigl(r(1 - n) + 1\bigr) s\, p (1 - p) \bigl(p - \frac{2s - 1}{s}\bigr)$ vanishes on $[0, 1]$ exactly at $0$, at the threshold and at $1$, is negative between $0$ and the threshold and positive between the threshold and $1$, and has negative slope at $0$ and at $1$ and positive slope at the threshold.

## Remarks

**The source's version.** L. Girardin and F. Débarre, arXiv:2101.11255v2, Section 1.3, "Derivation of the reaction–diffusion system": "Defining $n(t,x)=n_{D}(t,x)+n_{O}(t,x)$ the total population density and $p(t,x)=\frac{n_{D}(t,x)}{n(t,x)}$ the proportion of allele $D$," and "we find that the equivalent system satisfied by $(p,n)$ is:", followed by its System (3) for general birth and death rates; Section 1.4, "Carrying capacity and gene drive typology": "In a spatially homogeneous setting, a population goes extinct if, and only if, its carrying capacity is zero."; Section 1.6, "Main results": "namely a constant death rate with logistic wild-type growth: $D(n)=1$, $B(n)=r(1-n)+1$.", followed by its Systems (9) and (10), and "For these systems, the eradication condition is $r<\frac{s}{1-s}$."

## Sources

- L. Girardin and F. Débarre, *Demographic feedbacks can hamper the spatial spread of a gene drive*, J. Math. Biol. 83(6–7) (2021), 67, <https://doi.org/10.1007/s00285-021-01702-2>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2101.11255v2.
- L. Girardin and F. Débarre, *Demographic feedbacks can hamper the spatial spread of a gene drive*, preprint arXiv:2101.11255v2 (2021), Section 1.3, System (3) and the release threshold $\theta = \frac{2s-1}{s}$; Section 1.6, Systems (9) and (10), the eradication condition $r \lt \frac{s}{1-s}$ and, in Section 1.6.1, the steady state $\bigl(\max(0, 1 - \frac{s}{r(1-s)}), 0\bigr)$, <https://arxiv.org/abs/2101.11255v2>.
