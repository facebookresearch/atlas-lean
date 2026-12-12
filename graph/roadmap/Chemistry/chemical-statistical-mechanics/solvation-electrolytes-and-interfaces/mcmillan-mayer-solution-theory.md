# McMillan-Mayer Theory of Solutions

At fixed solvent activity, the osmotic pressure of a solution is exactly the pressure of an effective one-component gas of solute particles interacting through solvent-averaged potentials of mean force, so its virial coefficients are Mayer integrals of those potentials.

Consider a classical mixture in a periodic box $\Lambda\subset\mathbb{R}^3$ of volume $V$ at temperature $T>0$, $\beta=1/(kT)$, of one solute species with activity $z_s>0$ and any number of solvent species held at fixed activities $\mathbf{z}_w$, with interactions that are stable and translation invariant. For solute positions $\mathbf{r}^N=(\mathbf{r}_1,\dots,\mathbf{r}_N)$ let $\Xi_w(\mathbf{r}^N)$ be the solvent grand partition function in the presence of those fixed solutes, including the solute-solute Boltzmann factor, and let $\Xi_w=\Xi_w(\varnothing)$. By translation invariance $\Xi_w(\mathbf{r}_1)/\Xi_w=:\theta$ does not depend on $\mathbf{r}_1$. Define the potentials of mean force $W_N$ and the effective activity $\zeta$ by

$$
e^{-\beta W_N(\mathbf{r}^N)}=\frac{\Xi_w(\mathbf{r}^N)}{\Xi_w\,\theta^N},\qquad \zeta=z_s\theta.
$$

Then the osmotic pressure $\Pi=p(z_s,\mathbf{z}_w)-p(0,\mathbf{z}_w)$ satisfies the exact finite-volume identity

$$
\beta\Pi V=\ln\left(1+\sum_{N\geq 1}\frac{\zeta^N}{N!}\int_{\Lambda^N}e^{-\beta W_N(\mathbf{r}^N)}\,d\mathbf{r}^N\right).
$$

Assume further that, as $V\to\infty$, $W_2(\mathbf{r}_1,\mathbf{r}_2)\to w(\lvert\mathbf{r}_1-\mathbf{r}_2\rvert)$ with $\int_{\mathbb{R}^3}\lvert e^{-\beta w(r)}-1\rvert\,d\mathbf{r}<\infty$, and that the infinite-volume $\beta\Pi$ and solute density $\rho$ are analytic in $\zeta$ near $0$ with coefficients equal to the limits of the finite-volume ones. Then $\beta\Pi=\rho+B_2\rho^2+O(\rho^3)$ as $\rho\to 0$, with

$$
B_2=-\frac{1}{2}\int_{\mathbb{R}^3}\left(e^{-\beta w(r)}-1\right)d\mathbf{r}.
$$

## Context

McMillan-Mayer theory justifies treating dissolved macromolecules, colloids and ions as a gas with solvent-averaged interactions, and it is the basis for interpreting measured osmotic second virial coefficients as integrals of potentials of mean force.

## Depends on

None.

## Proof depends on

None.

## Expansion

The full grand partition function is $\Xi=\sum_N\frac{z_s^N}{N!}\int\Xi_w(\mathbf{r}^N)\,d\mathbf{r}^N$, and dividing by $\Xi_w$ and using the definition of $W_N$ gives the identity, since $\beta pV=\ln\Xi$. The finite-volume expansion gives $\beta\Pi V=\zeta V+\frac{\zeta^2}{2}\int\int(e^{-\beta W_2}-1)+O(\zeta^3)$ and $\rho=\zeta\,\partial_\zeta(\beta\Pi)$, whose inversion to second order yields $B_2=-b_2$ with $b_2=\frac12\int(e^{-\beta w}-1)$. Prerequisites are the grand canonical formalism for mixtures, stability of interactions to make all partition functions finite, the thermodynamic-limit interchange assumed in the hypotheses, and formal power series inversion.

## Sources

- W. G. McMillan and J. E. Mayer, The statistical thermodynamics of multicomponent systems, J. Chem. Phys. 13 (1945) 276-305. [doi:10.1063/1.1724036](https://doi.org/10.1063/1.1724036)
