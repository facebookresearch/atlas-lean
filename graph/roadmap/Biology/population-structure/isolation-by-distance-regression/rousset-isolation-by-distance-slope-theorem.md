# Rousset's isolation-by-distance regression slope theorem

This node covers F. Rousset's theorem (1997) establishing the asymptotic linear relationship between pairwise genetic differentiation $F_{ST} / (1 - F_{ST})$ and geographic distance (in 1D) or log-distance (in 2D) in a stepping-stone lattice population. Consider a 1D or 2D stepping-stone model with local deme density $D$, finite-variance axial dispersal variance $\sigma^2$, and small mutation rate $\mu \to 0^+$. Let $Q(r)$ denote the equilibrium probability of identity by descent for two genes separated by geographic distance $r$, and define pairwise differentiation $F_{ST}(r) = (Q(0) - Q(r)) / (1 - Q(r))$. Rousset proved that in the low-mutation regime ($\mu \to 0^+$ with $r$ in the intermediate spatial range $1 \ll r \ll \sigma / \sqrt{\mu}$),

$$
\frac{F_{ST}(r)}{1 - F_{ST}(r)} \sim \begin{cases} \dfrac{r}{4 D \sigma^2} & (d = 1), \\[8pt] \dfrac{\ln r}{4 \pi D \sigma^2} + \text{const} & (d = 2), \end{cases}
$$

showing that the regression slope directly identifies Wright's neighborhood size $N_b = 4\pi D\sigma^2$ in two dimensions independently of the unknown mutation rate $\mu$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fourier-analytic stationary equations for the IBD probabilities $Q(r)$ on 1D and 2D stepping-stone lattices with finite-variance dispersal kernel and mutation rate $\mu > 0$.
2. Exact asymptotic expansion of the Green's-function difference $G_\mu(0) - G_\mu(r)$ as $\mu \to 0^+$ in $d = 1$ (linear in $r$) and $d = 2$ (logarithmic potential $\frac{1}{2\pi\sigma^2}\ln r$).
3. Derivation of Rousset's ratio $F_{ST}(r) / (1 - F_{ST}(r))$ showing cancellation of $\mu$ and exact identification of the slope $(4 D \sigma^2)^{-1}$ in 1D and $(4\pi D\sigma^2)^{-1}$ in 2D.

## Sources

- F. Rousset, "Genetic differentiation and estimation of gene flow from $F$-statistics under isolation by distance", *Genetics* 145 (1997), 1219–1228.
- F. Rousset, *Genetic Structure and Selection in Subdivided Populations*, Monographs in Population Biology, Vol. 40, Princeton University Press, Princeton, 2004.
