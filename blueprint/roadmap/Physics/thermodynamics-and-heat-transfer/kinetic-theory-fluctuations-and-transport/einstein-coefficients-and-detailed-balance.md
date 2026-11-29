# Einstein coefficients from detailed balance

If two levels with degeneracies $g_1,g_2$ and gap $\hbar\omega$ exchange energy with isotropic radiation only by absorption, stimulated emission and spontaneous emission, detailed balance with Boltzmann populations at every temperature forces $g_1B_{12} = g_2B_{21}$ and an equilibrium energy density $(A_{21}/B_{21})/(e^{\hbar\omega/k_BT}-1)$.

Let $A_{21}>0$, $B_{12},B_{21}>0$ be constants, and for each $T>0$ let $u_T>0$ be the radiation energy density per unit angular frequency at $\omega$. Suppose that for every $T>0$ the level populations have the [Boltzmann ratio](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md) $N_2/N_1 = (g_2/g_1)e^{-\hbar\omega/k_BT}$ and the transitions balance:

$$N_1B_{12}u_T = N_2\left(A_{21}+B_{21}u_T\right).$$

If moreover $u_T\to\infty$ as $T\to\infty$, then $g_1B_{12} = g_2B_{21}$ and

$$u_T = \frac{A_{21}/B_{21}}{e^{\hbar\omega/k_BT}-1}\qquad(T>0).$$

If $u_T$ is Planck's law $u_T = \frac{\hbar\omega^3}{\pi^2c^3}\frac{1}{e^{\hbar\omega/k_BT}-1}$, then $A_{21}/B_{21} = \hbar\omega^3/(\pi^2c^3)$.

## Depends on

- [Boltzmann probability of a state](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md)

## Proof depends on

- [Boltzmann probability of a state](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/boltzmann-prob.md)

## Expansion

Solving the balance gives $u_T = A_{21}/\left((g_1/g_2)B_{12}e^{\hbar\omega/k_BT}-B_{21}\right)$; positivity for all $T$ forces $(g_1/g_2)B_{12}\ge B_{21}$, and divergence as $T\to\infty$ (where the exponential tends to $1$) forces equality. Comparing with Planck's law fixes the ratio. Stimulated emission is thus required for equilibrium with a Planck spectrum.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 42-5: [Chapter 42](https://www.feynmanlectures.caltech.edu/I_42.html).
