# Leighton photostationary state for the tropospheric NO–NO2–O3 triad

In the closed triad of $\mathrm{NO_2}$ photolysis, ozone formation, and titration by $\mathrm{NO}$, the totals $N = [\mathrm{NO}] + [\mathrm{NO_2}]$ and $X = [\mathrm{O_3}] + [\mathrm{NO_2}]$ are conserved; for $N, X > 0$ the unique admissible steady state obeys the Leighton relation $[\mathrm{O_3}] = J_{\mathrm{NO_2}}[\mathrm{NO_2}]/(k_1[\mathrm{NO}])$.

**Setting.** Consider the reactions

$$
\mathrm{NO_2} + h\nu \xrightarrow{J} \mathrm{NO} + \mathrm{O}, \qquad \mathrm{O} + \mathrm{O_2} + M \to \mathrm{O_3} + M, \qquad \mathrm{NO} + \mathrm{O_3} \xrightarrow{k_1} \mathrm{NO_2} + \mathrm{O_2},
$$

with constant photolysis frequency $J = J_{\mathrm{NO_2}} > 0$ (fixed sunlight) and rate coefficient $k_1 > 0$ (fixed temperature). Assume that atomic oxygen is in quasi-steady state and every O atom forms ozone, because $\mathrm{O_2}$ and $M$ are abundant, and that no other reaction affects $\mathrm{NO}$, $\mathrm{NO_2}$ or $\mathrm{O_3}$. The rate equations are

$$
\frac{d[\mathrm{NO_2}]}{dt} = -J[\mathrm{NO_2}] + k_1[\mathrm{NO}][\mathrm{O_3}] = -\frac{d[\mathrm{NO}]}{dt} = -\frac{d[\mathrm{O_3}]}{dt}.
$$

**Theorem.** The totals $N = [\mathrm{NO}] + [\mathrm{NO_2}]$ and $X = [\mathrm{O_3}] + [\mathrm{NO_2}]$ are constant in time. If $N > 0$ and $X > 0$, there is exactly one steady state with all three concentrations nonnegative; at it $x = [\mathrm{NO_2}]$ lies strictly between $0$ and $\min\{N, X\}$,

$$
x = \frac{1}{2}\left(N + X + \frac{J}{k_1} - \sqrt{\left(N + X + \frac{J}{k_1}\right)^2 - 4NX}\right),
$$

the Leighton relation $[\mathrm{O_3}] = J[\mathrm{NO_2}]/(k_1[\mathrm{NO}])$ holds, the net ozone production $J[\mathrm{NO_2}] - k_1[\mathrm{NO}][\mathrm{O_3}]$ is zero, and every admissible solution converges to this steady state.

*Proof.* The three derivatives are $\pm$ one expression, so $N$ and $X$ have zero derivative. Writing $[\mathrm{NO}] = N - x$ and $[\mathrm{O_3}] = X - x$ with $0 \le x \le m = \min\{N, X\}$ reduces the system to $x' = f(x)$ with $f(x) = k_1(N - x)(X - x) - Jx$. Since $f(0) = k_1NX > 0$ and $f(m) = -Jm < 0$, the convex quadratic $f$ has exactly one root in $(0, m)$, and its other root exceeds $m$, so it is not admissible; the smaller root of $k_1x^2 - (k_1(N + X) + J)x + k_1NX = 0$ is the displayed formula. As $f > 0$ to the left of the root and $f < 0$ to its right on $[0, m]$, every admissible solution converges to it. Setting $f = 0$ gives the Leighton relation.

For $N = 0$ the steady state has $[\mathrm{NO}] = [\mathrm{NO_2}] = 0$ and the Leighton ratio is undefined. The triad recycles ozone without producing it: it relaxes toward the ratio $[\mathrm{NO_2}]/[\mathrm{NO}] = k_1[\mathrm{O_3}]/J$ on the time scale set by $J$ and $k_1[\mathrm{O_3}]$, a few minutes in typical midday sunlight, but net ozone formation requires another route from $\mathrm{NO}$ to $\mathrm{NO_2}$, through peroxy radicals. The ratio $J[\mathrm{NO_2}]/(k_1[\mathrm{NO}][\mathrm{O_3}])$ measured in air is the Leighton ratio, which equals one at photostationarity in this closed triad, though not during its transients.

## Depends on

- [Actinic flux and first-order atmospheric photolysis rate coefficient](../atmospheric-composition-and-lifetimes/actinic-flux-and-photolysis-rate-coefficient.md)

## Proof depends on

None.

## Sources

- P. A. Leighton, Photochemistry of Air Pollution, Academic Press (1961), Chapter VI
- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Section 6.2
- D. D. Parrish et al., Measurements of the NOx–O3 photostationary state at Niwot Ridge, Colorado, J. Geophys. Res. 91 (1986), 5361–5370, [DOI:10.1029/JD091iD05p05361](https://doi.org/10.1029/JD091iD05p05361)
