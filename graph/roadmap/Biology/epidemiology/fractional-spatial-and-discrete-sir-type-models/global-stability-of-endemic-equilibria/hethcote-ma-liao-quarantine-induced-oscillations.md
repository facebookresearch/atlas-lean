# Hethcote–Ma–Liao quarantine-induced periodic oscillations

In the SIQR epidemic with constant recruitment, per-capita mortality and quarantine-adjusted incidence $\beta SI/(N-Q)$, the disease-free state is stable below the quarantine reproduction number threshold and a unique endemic equilibrium exists above it, which for some parameters is unstable with periodic solutions.

Let $S,I,Q,R\ge 0$ with $S+I+R>0$, $N=S+I+Q+R$, satisfy the SIQR model with constant recruitment $A>0$ into $S$, per-capita natural death rate $d>0$, transmission coefficient $\beta>0$, quarantine rate $\delta>0$ of infectives, recovery rates $\gamma>0$ from $I$ and $\epsilon>0$ from $Q$, and disease-induced death rates $\alpha_1,\alpha_2\ge 0$ in $I$ and $Q$; the set $\{S+I+R>0\}$ is positively invariant because $S'=A>0$ wherever $S=0$:

**Theorem (Hethcote, Ma and Liao, 2002).** Under the hypotheses above, with

$$
S'=A-\frac{\beta SI}{N-Q}-dS,\quad I'=\Bigl(\frac{\beta S}{N-Q}-(\gamma+\delta+d+\alpha_1)\Bigr)I,\quad Q'=\delta I-(\epsilon+d+\alpha_2)Q,\quad R'=\gamma I+\epsilon Q-dR,
$$

and $R_q=\beta/(\gamma+\delta+d+\alpha_1)$, the disease-free equilibrium $(A/d,0,0,0)$ is locally asymptotically stable if $R_q<1$ and unstable if $R_q>1$; if $R_q>1$ there is a unique endemic equilibrium, determined by $S=(N-Q)/R_q$ and the balance $A=(\gamma+\delta+d+\alpha_1)I+dS$; and the source shows that for suitable parameter values this endemic equilibrium is unstable and periodic solutions arise through a Hopf bifurcation. Separately, for its SIQS and SIQR models with standard incidence $\beta SI/N$ (different equations), the source shows that the endemic equilibria are asymptotically stable.

## Depends on

None.

## Proof depends on

- [Supercritical and subcritical planar Hopf bifurcation](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/supercritical-and-subcritical-hopf-bifurcation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Six quarantine models, their reproduction numbers and disease-free stability.
2. Stability of endemic equilibria under standard incidence by Lyapunov and Dulac arguments.
3. Characteristic polynomial of the quarantine-adjusted SIQR model and the Hopf bifurcation.

## Sources

- [H. Hethcote, Z. Ma and S. Liao, *Effects of quarantine in six endemic models for infectious diseases*, Mathematical Biosciences 180 (2002), 141-160](https://doi.org/10.1016/S0025-5564(02)00111-6)
