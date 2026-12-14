# Lindemann–Hinshelwood termolecular association rate law in the atmosphere

Eliminating the energized adduct of $A + B \rightleftharpoons AB^{*}$, $AB^{*} + M \to AB + M$ by the quasi-steady-state approximation gives the effective second-order rate coefficient $k([M]) = k_0[M]k_\infty/(k_0[M] + k_\infty)$, which increases from the termolecular limit $k_0[M]$ to the high-pressure limit $k_\infty$.

Consider the elementary steps

$$
A + B \xrightarrow{k_a} AB^{*}, \qquad AB^{*} \xrightarrow{k_b} A + B, \qquad AB^{*} + M \xrightarrow{k_c} AB + M,
$$

with constant (fixed-temperature) rate coefficients $k_a, k_b, k_c > 0$, where $M$ is any third body (in air, mostly $\mathrm{N_2}$ and $\mathrm{O_2}$) with number density $[M] > 0$. For a mixture of colliders $M_i$ with different efficiencies, $k_c[M]$ stands for $\sum_i k_{c,i}[M_i]$, so $[M]$ is an effective collision density at fixed collider composition. Assume the quasi-steady-state approximation $d[AB^{*}]/dt = 0$ for the short-lived adduct, which is accurate when the adduct lifetime $1/(k_b + k_c[M])$ is much shorter than the time scales on which $[A]$, $[B]$ and $[M]$ change.

**Theorem.** Define the low-pressure limit $k_0 = k_a k_c/k_b$, a termolecular coefficient in $\mathrm{cm^6\,molecule^{-2}\,s^{-1}}$, and the high-pressure limit $k_\infty = k_a$. Under these assumptions $AB$ forms at the rate $k([M])\,[A][B]$ with

$$
k([M]) = \frac{k_a k_c [M]}{k_b + k_c[M]} = \frac{k_0[M]\,k_\infty}{k_0[M] + k_\infty}.
$$

The map $[M] \mapsto k([M])$ is strictly increasing on $(0, \infty)$, satisfies $k([M]) < \min\{k_0[M], k_\infty\}$, and has the limits $k([M])/(k_0[M]) \to 1$ as $[M] \to 0$ and $k([M]) \to k_\infty$ as $[M] \to \infty$.

*Proof.* The steady-state condition $k_a[A][B] = (k_b + k_c[M])[AB^{*}]$ gives $[AB^{*}] = k_a[A][B]/(k_b + k_c[M])$, and the formation rate of $AB$ is $k_c[M][AB^{*}]$, which is the first expression. Dividing numerator and denominator by $k_b$ and substituting $k_0$ and $k_\infty$ gives the second. Writing $1/k = 1/(k_0[M]) + 1/k_\infty$ as a sum of two positive terms shows $1/k > 1/k_\infty$ and $1/k > 1/(k_0[M])$, and that $1/k$ strictly decreases as $[M]$ increases. The limits follow from $k/(k_0[M]) = k_\infty/(k_0[M] + k_\infty)$.

In the atmosphere $[M]$ falls roughly exponentially with height, so at fixed coefficients an association reaction such as $\mathrm{OH} + \mathrm{NO_2} + M \to \mathrm{HNO_3} + M$ moves toward its third-order branch with altitude; whether it actually crosses from near the high-pressure limit depends on where $k_0[M]$ equals $k_\infty$, and temperature changes the coefficients themselves. Measured fall-off curves are broader than this two-parameter form, and evaluated kinetic data multiply it by an empirical broadening factor; the formula above is the mechanistic limit with a single energized state.

## Depends on

- [The Arrhenius rate constant is positive](../../../../Chemistry/chemical-kinetics/arrhenius-law/arrhenius-pos.md)

## Proof depends on

None.

## Sources

- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Section 3.5
- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 9.1.2; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
