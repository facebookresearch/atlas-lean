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

The proof is short. By periodicity $\int_0^{\lambda}s'\,dx=0$, so $\tau_b=\frac{1}{\lambda}\int_0^{\lambda}(P-p_w)s'\,dx$. The integrand vanishes off $\mathcal{C}$, and $s'=b'$ almost everywhere on $\mathcal{C}$. Bounding $b'$ by $\tan\beta_{\max}$ against the nonnegative weight $P-p_w$, whose mean is $N$, gives the claim.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Iken, The effect of the subglacial water pressure on the sliding velocity of a glacier in an idealized numerical model, Journal of Glaciology 27 (1981), pp. 407-421, [DOI:10.3189/s0022143000011448](https://doi.org/10.3189/s0022143000011448).
- C. Schoof, The effect of cavitation on glacier sliding, Proceedings of the Royal Society A 461 (2005), pp. 609-627, [DOI:10.1098/rspa.2004.1350](https://doi.org/10.1098/rspa.2004.1350).
- K. M. Cuffey and W. S. B. Paterson, The Physics of Glaciers, 4th ed., Academic Press (2010).
