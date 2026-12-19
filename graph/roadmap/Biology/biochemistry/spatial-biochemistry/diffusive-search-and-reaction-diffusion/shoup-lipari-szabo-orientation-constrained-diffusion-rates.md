# Shoup-Lipari-Szabo theorem: diffusion-controlled rate constants for reactive patches with rotational diffusion

When only a small patch of a diffusing sphere is reactive, the diffusion-controlled rate constant is reduced far less than the patch's area fraction, because rotational and translational diffusion bring the patch back to encounters; an explicit constant-flux approximation gives the rate.

Let a sphere of radius $R$ carry an absorbing patch of angular half-width $\theta_0\in(0,\pi]$, its remaining surface reflecting, and let point reactants diffuse with relative translational diffusion coefficient $D>0$ while the sphere rotates with rotational diffusion coefficient $D_R\ge0$. Let $k(\theta_0,D_R)$ be the steady-state rate constant, $k_D=4\pi DR$ the Smoluchowski rate of a fully absorbing sphere and $f=(1-\cos\theta_0)/2$ the area fraction of the patch.

**Theorem (Shoup, Lipari and Szabo, 1981).** Under the hypotheses above, the rate is increasing in $\theta_0$ and in $D_R$ and satisfies the bounds below; for an immobile sphere and a small patch it behaves like the patch radius rather than the patch area, and the source's constant-flux approximation gives explicit formulas that agree closely with exact numerical solutions:

$$
f\,k_D\ \le\ k(\theta_0,D_R)\ \le\ k_D,\qquad k(\theta_0,0)=\frac{\theta_0}{\pi}\,k_D\,\bigl(1+o(1)\bigr)\quad(\theta_0\to0).
$$

The small-patch asymptotic is the capacitance $4Da$ of an absorbing disk of radius $a=R\sin\theta_0$ on a reflecting surface; as $D_R\to\infty$ the patch sweeps the sphere and the rate tends to $k_D$.

## Depends on

None.

## Proof depends on

- [Smoluchowski's steady radial current](../../../../Biology/biophysics/diffusion-limited-rate/current-eq-smoluchowski.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Translational-rotational diffusion equation for a patchy sphere and the steady-state flux.
2. Mixed boundary conditions (reactive patch, reflecting remainder) and Legendre expansion.
3. Constant-flux approximation and the resulting explicit rate formula.
4. Monotonicity, bounds and limits, including the Smoluchowski limit $\theta_0=\pi$.

## Sources

- [D. Shoup, G. Lipari and A. Szabo, *Diffusion-controlled bimolecular reaction rates. The effect of rotational diffusion and orientation constraints*, Biophysical Journal 36(3) (1981), 697-714.](https://doi.org/10.1016/S0006-3495(81)84759-5)
