# Iken Bound on Basal Drag with Cavitation

For steady frictionless sliding of ice over a periodic rigid bed with water-filled cavities, the mean basal shear stress cannot exceed the effective pressure times the maximum stoss-side bed slope.

Consider steady two-dimensional sliding in the $+x$ direction over a rigid impermeable bed $z=b(x)$. Here $b$ is Lipschitz and $\lambda$-periodic, and $\tan\beta_{\max}=\operatorname{ess\,sup}_x b'(x)>0$. Let the lower ice surface be $z=s(x)$, where $s$ is Lipschitz and $\lambda$-periodic with $s\geq{b}$. The contact set is $\mathcal{C}=\{x:s(x)=b(x)\}$, and the cavities are where $s>b$. Assume the following.

- Contact is frictionless, so the bed exerts only a normal pressure $P(x)\geq0$ on the ice base, measured per unit length of boundary.
- Cavities are filled with water at uniform pressure $p_w$, so $P=p_w$ off $\mathcal{C}$.
- Contact persists only under compression at least $p_w$, so $P\geq{p_w}$ on $\mathcal{C}$.
- Vertical force balance over one period gives the overburden pressure $p_i$.

With the effective pressure $N=p_i-p_w\geq0$, the vertical balance and the mean drag are

$$p_i=\frac{1}{\lambda}\int_0^{\lambda}P(x)\,dx,\qquad \tau_b=\frac{1}{\lambda}\int_0^{\lambda}P(x)\,s'(x)\,dx.$$

Then the mean basal drag satisfies Iken's bound

$$\tau_b\leq N\tan\beta_{\max}.$$

In particular, no steady cavitating sliding state exists with $\tau_b>N\tan\beta_{\max}$. In Schoof's Newtonian small-slope sliding law with cavitation, the steady drag as a function of sliding speed is therefore bounded by this value for every speed.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Iken, The effect of the subglacial water pressure on the sliding velocity of a glacier in an idealized numerical model, *Journal of Glaciology* 27 (1981), no. 97, pp. 407-421, [DOI:10.3189/s0022143000011448](https://doi.org/10.3189/s0022143000011448), at the derivation of the upper bound on the basal shear stress of a glacier sliding over a bed with water-filled cavities, the effective pressure times the tangent of the steepest stoss-side bed slope, for the bound $\tau_b\leq N\tan\beta_{\max}$ (not read; unverified).
- C. Schoof, The effect of cavitation on glacier sliding, *Proceedings of the Royal Society A* 461 (2005), no. 2055, pp. 609-627, [DOI:10.1098/rspa.2004.1350](https://doi.org/10.1098/rspa.2004.1350), at the formulation of steady frictionless sliding with cavitation over a periodic bed and the section proving that the steady drag obeys Iken's bound at every sliding speed, for the setup, the bound and the last sentence (not read; unverified).
