# Berg–Purcell and Bialek–Setayeshgar physical limit to chemoreception

This node covers the physical limits on how precisely a cell can measure a ligand concentration, from H. C. Berg and E. M. Purcell (1977), the perfect-absorber comparison of R. G. Endres and N. S. Wingreen (2008), and the receptor-kinetics estimate of W. Bialek and S. Setayeshgar (2005). Consider a spherical cell (or receptor) of radius $a > 0$ estimating an ambient ligand concentration $c > 0$ of molecules diffusing with diffusion coefficient $D > 0$, by averaging over a measurement time $T \gg a^2 / D$. The first two limits have the form $(\delta c / c)^2 = 1/(\gamma\, D a c T)$ for a constant $\gamma$ fixed by the geometry.

1. *Perfectly monitoring sphere* (Berg and Purcell, 1977): a cell that counts the molecules inside a sphere of radius $a$, through which they diffuse freely, and averages the count over time $T$ estimates $c$ with fractional variance

    $$
    \left(\frac{\delta c}{c}\right)^2 = \frac{3}{5\pi D a c T},
    $$

    that is, $\gamma = 5\pi/3$.

2. *Perfectly absorbing sphere* (Endres and Wingreen, 2008): a sphere that absorbs every molecule reaching its surface receives on average $4\pi D a c T$ molecules in time $T$ (the Smoluchowski current $4\pi D a c$), a Poisson number, so counting them gives $(\delta c / c)^2 = 1/(4\pi D a c T)$, that is, $\gamma = 4\pi$. This is smaller than for the monitoring sphere because no molecule is counted twice.

3. *Bialek–Setayeshgar estimate* (2005): for a single receptor of size $a$ that binds ligand at rate $k_{\text{on}} c$ and releases it at rate $k_{\text{off}}$, linearizing the coupled diffusion–binding dynamics and applying the fluctuation–dissipation theorem gives

    $$
    \left(\frac{\delta c}{c}\right)^2 = \frac{1}{\pi D a c T} + \frac{2}{k_{\text{on}} c (1 - \bar{n}) T},
    $$

    where $\bar n = c/(c + K_D)$, with $K_D = k_{\text{off}}/k_{\text{on}}$, is the mean receptor occupancy. The second term is the binding–unbinding noise of a two-state receptor in a well-mixed bath. The first term is an estimate: Kaizu et al. (2014) revisited the calculation and found a diffusion term that agrees with Berg and Purcell's expression (up to a geometric factor) rather than with Bialek and Setayeshgar's, the two differing by a factor $1/(2(1 - \bar n))$; their particle-based simulations agree with their expression.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Autocorrelation function of the Poisson particle count inside a sphere of radius $a$ under 3D Brownian diffusion, yielding the Berg–Purcell limit $T \operatorname{Var}(\bar{N}_T) / \langle N \rangle^2 \to 3/(5\pi D a c)$ as $T \to \infty$.
2. The Smoluchowski current $4\pi D a c$ into a perfectly absorbing sphere and the Poisson counting limit $(\delta c / c)^2 = 1/(4\pi D a c T)$.
3. The occupancy noise $2/(k_{\text{on}} c (1 - \bar n) T)$ of a single two-state receptor, and the linear-response estimate of the diffusion term (Bialek and Setayeshgar, 2005) with its revision by Kaizu et al. (2014).

## Sources

- H. C. Berg and E. M. Purcell, "Physics of chemoreception", *Biophysical Journal* 20 (1977), 193–219.
- W. Bialek and S. Setayeshgar, "Physical limits to biochemical signaling", *Proceedings of the National Academy of Sciences* 102 (2005), 10040–10045.
- R. G. Endres and N. S. Wingreen, "Accuracy of direct gradient sensing by single cells", *Proceedings of the National Academy of Sciences* 105 (2008), 15749–15754.
- K. Kaizu, W. de Ronde, J. Paijmans, K. Takahashi, F. Tostevin, and P. R. ten Wolde, "The Berg–Purcell limit revisited", *Biophysical Journal* 106 (2014), 976–985.
