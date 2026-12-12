# Bochkov–Kuzovlev Nonlinear Fluctuation–Dissipation Relations

For a classical system driven out of canonical equilibrium by a time-dependent field coupled to an even observable, the exclusive work satisfies an exact generating-functional identity relating forward averages to time-reversed averages, which contains all nonlinear fluctuation-dissipation relations.

Let $\Gamma=(q,p)\in\mathbb{R}^{2N}$, $\Gamma^{*}=(q,-p)$, and $\beta>0$. Let $H_{0},A\in C^{2}(\mathbb{R}^{2N})$ be even under time reversal, $H_{0}(\Gamma^{*})=H_{0}(\Gamma)$ and $A(\Gamma^{*})=A(\Gamma)$, with $Z_{0}=\int e^{-\beta H_{0}}d\Gamma<\infty$. Let $f:[0,\tau]\to\mathbb{R}$ be continuous, assume the Hamiltonian flow of $H_{t}=H_{0}-f(t)A$ exists globally, and write $\langle\cdot\rangle_{f}$ for averages over trajectories with $\Gamma_{0}\sim Z_{0}^{-1}e^{-\beta H_{0}}$. Define the exclusive work

$$
W_{0}=\int_{0}^{\tau}f(t)\,\frac{d}{dt}A(\Gamma_{t})\,dt=H_{0}(\Gamma_{\tau})-H_{0}(\Gamma_{0}),
$$

the reversed protocol $\tilde f(t)=f(\tau-t)$, and for a path $a\in C([0,\tau])$ its reversal $\tilde a(t)=a(\tau-t)$. Then for every bounded measurable functional $\mathcal{F}$ on $C([0,\tau])$

$$
\big\langle e^{-\beta W_{0}}\,\mathcal{F}[A(\Gamma_{\cdot})]\big\rangle_{f}=\big\langle\mathcal{F}[\widetilde{A(\Gamma_{\cdot})}]\big\rangle_{\tilde f},
$$

and in particular $\langle e^{-\beta W_{0}}\rangle_{f}=1$. This differs from the Jarzynski equality, which uses the inclusive work $H_{\tau}(\Gamma_{\tau})-H_{0}(\Gamma_{0})$ and involves a free-energy difference.

## Context

The Bochkov-Kuzovlev relations were the first exact nonlinear generalizations of the fluctuation-dissipation theorem, expressing higher-order response functions of molecular systems through equilibrium correlation functions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Along the flow of $H_{t}$ one has $\frac{d}{dt}H_{0}=f(t)\{A,H_{0}\}=f(t)\frac{d}{dt}A$, which gives the second expression for $W_{0}$ and the identity $e^{-\beta H_{0}(\Gamma_{0})}e^{-\beta W_{0}}=e^{-\beta H_{0}(\Gamma_{\tau})}$. Substitute $\Gamma'=\Gamma_{\tau}^{*}$: by time-reversal symmetry, the trajectory of $\tilde f$ started at $\Gamma'$ is $s\mapsto\Gamma_{\tau-s}^{*}$, so $A$ along it is the reversal of $A$ along the forward path, and Liouville's theorem gives unit Jacobian. Key sub-lemmas: Liouville's theorem for time-dependent Hamiltonians, the time-reversal conjugation of flows for Hamiltonians even in momenta, and measurability of the path functional. Functional Taylor expansion of the identity in powers of $f$ produces the hierarchy of nonlinear fluctuation-dissipation relations.

## Sources

- [G. N. Bochkov and Yu. E. Kuzovlev, Nonlinear fluctuation-dissipation relations and stochastic models in nonequilibrium thermodynamics: I. Generalized fluctuation-dissipation theorem, Physica A 106 (1981), 443-479](https://doi.org/10.1016/0378-4371%2881%2990122-9)
