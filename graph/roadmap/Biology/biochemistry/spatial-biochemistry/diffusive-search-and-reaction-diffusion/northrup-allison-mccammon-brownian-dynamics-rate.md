# Northrup-Allison-McCammon theorem: exact rate formula for diffusion-influenced reactions from escape probabilities at two radii

The rate constant of a diffusion-influenced reaction equals the Debye rate to a sphere times the probability of reacting before escaping; when that probability does not depend on the entry point, it is obtained exactly from simulations truncated at a finite outer sphere.

Let a reacting pair diffuse with relative diffusion coefficient $D>0$ in a potential $U$, with arbitrary (possibly anisotropic) reactive dynamics inside the sphere $|r|<b$ and, for $|r|\ge b$, isotropic diffusion in a spherically symmetric potential $U(r)$ with $\int_b^\infty e^{\beta U(r)}r^{-2}dr<\infty$, $\beta=1/(k_BT)$. Let $k_D(r)=4\pi D\bigl(\int_r^\infty e^{\beta U(\rho)}\rho^{-2}d\rho\bigr)^{-1}$. For $q>b$ let $\beta_q$ be the probability that a trajectory started uniformly on $|r|=b$ reacts before reaching $|r|=q$, $\beta_\infty$ the probability that it ever reacts, and $\Omega=k_D(b)/k_D(q)$.

**Theorem (Northrup, Allison and McCammon, 1984).** Under the hypotheses above, the bimolecular rate constant is $k=k_D(b)\,\beta_\infty$; if moreover the probabilities of reacting before reaching $|r|=q$ and of ever reacting are the same for every entry point on $|r|=b$ (for instance when the reactive dynamics are rotationally invariant), then:

$$
k=\frac{k_D(b)\,\beta_q}{1-(1-\beta_q)\,\Omega},\qquad \Omega=\frac{k_D(b)}{k_D(q)}\in(0,1).
$$

Here $\Omega$ is the probability that diffusion started anywhere on $|r|=q$ reaches $|r|=b$ before escaping to infinity, independent of the starting point by the radial symmetry outside $b$; the formula follows from the renewal relation $\beta_\infty=\beta_q+(1-\beta_q)\Omega\beta_\infty$, which needs only that continuation probabilities are independent of the entry point, not that return positions are uniform. Resetting returning trajectories to uniform positions on $|r|=b$ is a separate idealization under which the same relation holds. In general, if $U$ is bounded at infinity, then $\beta_q\to\beta_\infty$ and $\Omega\to0$ as $q\to\infty$, so the right side converges to $k$; this delimits the large-outer-radius approximation used in simulations.

## Depends on

None.

## Proof depends on

- [Steady radial current with an interaction potential](../../../../Biology/biophysics/diffusion-limited-rate/current-eq.md)
- [Smoluchowski's steady radial current](../../../../Biology/biophysics/diffusion-limited-rate/current-eq-smoluchowski.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Steady diffusion with a spherically symmetric potential and the Debye rate k_D(r).
2. First arrivals from infinity are uniform on the sphere of radius b; rate equals k_D(b) times the eventual reaction probability.
3. Return probability from radius q to radius b for radial diffusion.
4. Renewal argument giving the truncated-simulation formula under isotropic returns.

## Sources

- [S. H. Northrup, S. A. Allison and J. A. McCammon, *Brownian dynamics simulation of diffusion-influenced bimolecular reactions*, Journal of Chemical Physics 80 (1984), 1517-1524.](https://doi.org/10.1063/1.446900)
