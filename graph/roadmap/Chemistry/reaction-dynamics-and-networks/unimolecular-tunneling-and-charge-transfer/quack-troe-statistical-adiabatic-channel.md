# Quack–Troe Statistical Adiabatic Channel Model

In the statistical adiabatic channel model the specific rate at fixed $E$ and $J$ is $k(E,J)=W(E,J)/(h\rho(E,J))$, where $W$ counts adiabatic channels whose potential maximum lies below $E$; it reduces to phase-space theory and to RRKM theory in limiting channel geometries.

Fix a total energy $E$ and total angular momentum quantum number $J$. Let $q\in[q_{\mathrm{r}},\infty)$ be the reaction coordinate (for example a fragment separation), and let $(V_a)_{a\in\mathcal{A}}$ be a family of continuous adiabatic channel potential curves $V_a:[q_{\mathrm{r}},\infty)\to\mathbb{R}$ labelled by the quantum numbers conserved along $q$ at total angular momentum $J$, each with a finite supremum $V_a^{\max}=\sup_q V_a(q)$. Define the number of open channels

$$
W(E,J)=\#\{a\in\mathcal{A}: V_a^{\max}\le E\},
$$

assumed finite, and let $\rho(E,J)>0$ be the reactant density of states at fixed $J$, with $h$ Planck's constant.

**Statement.** (i) Assume that all reactant states at $(E,J)$ are equally populated, that motion along $q$ is adiabatic in each channel, and that a channel transmits with probability one if $E\ge V_a^{\max}$ and zero otherwise. Then the specific rate constant is

$$
k_{\mathrm{SACM}}(E,J)=\frac{W(E,J)}{h\,\rho(E,J)} .
$$

(ii) Loose limit: if every channel has the form $V_a(q)=\varepsilon_{\alpha(a)}+V(q)+\hbar^2 l_a(l_a+1)/(2\mu q^2)$ with $V(q)=-C_nq^{-n}$, $n>2$, labelled by fragment states $\alpha$ and orbital quantum numbers $l_a$ obeying the triangle condition with $J$, then $W(E,J)=N_{\mathrm{PST}}(E,J)$ and $k_{\mathrm{SACM}}=k_{\mathrm{PST}}$.

(iii) Tight limit: if all channel maxima occur at a common point $q^\ddagger$ with $V_a(q^\ddagger)=E_0+\varepsilon^\ddagger_a$, where $(\varepsilon_a^\ddagger)$ are the transition-state levels at angular momentum $J$, then $W(E,J)=N^\ddagger(E-E_0)$ and $k_{\mathrm{SACM}}$ is the RRKM rate.

(iv) $W(E,J)$ is nondecreasing in $E$, and $W(E,J)\le\#\{a: V_a(q)\le E\}$ for every fixed $q$, so the channel count is at most the number of energetically allowed states on any fixed surface $q=\mathrm{const}$.

## Context

The statistical adiabatic channel model interpolates between loose and tight transition states by following individual quantum states adiabatically along the reaction coordinate. It is a standard tool for simple bond fission and radical recombination rates.

## Depends on

- [Rice–Ramsperger–Kassel–Marcus Microcanonical Rate Formula](rrkm-microcanonical-unimolecular-rate.md)
- [Pechukas–Light Phase-Space Theory Rate](pechukas-light-phase-space-theory.md)

## Proof depends on

- [Rice–Ramsperger–Kassel–Marcus Microcanonical Rate Formula](rrkm-microcanonical-unimolecular-rate.md)
- [Pechukas–Light Phase-Space Theory Rate](pechukas-light-phase-space-theory.md)

## Expansion

Item (i) is the microcanonical flux-over-population argument with transmission given by a step function of $E-V_a^{\max}$ in each channel, summed over channels. Item (ii) follows because the maximum of $\varepsilon_\alpha+V(q)+L_lq^{-2}$ is $\varepsilon_\alpha+B(l)$, which reproduces the phase-space-theory constraint set exactly, and item (iii) follows because the open-channel condition becomes $\varepsilon_a^\ddagger\le E-E_0$. Item (iv) holds because $V_a^{\max}\ge V_a(q)$ for every $q$. Prerequisites include the adiabatic-channel transmission hypothesis stated as a definition, the counting bijections in (ii) and (iii), and the phase-space-theory barrier formula.

## Sources

- [M. Quack and J. Troe, Specific rate constants of unimolecular processes II. Adiabatic channel model, Ber. Bunsenges. Phys. Chem. 78 (1974) 240–252](https://doi.org/10.1002/bbpc.19740780306)
