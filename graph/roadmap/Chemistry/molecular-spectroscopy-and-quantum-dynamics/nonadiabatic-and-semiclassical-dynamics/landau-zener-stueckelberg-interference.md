# Landau-Zener-Stueckelberg Double-Passage Interference Formula

In the adiabatic-impulse model of a two-state system crossing the same avoided crossing twice, the final transition probability is $4p(1-p)\sin^2\Phi_{\mathrm{St}}$, where $p$ is the single-passage Landau-Zener probability and $\Phi_{\mathrm{St}}$ is the Stueckelberg phase.

**Single passage.** Let $\hbar>0$, $\alpha>0$, $V\in\mathbb{R}$, and set $\delta=V^2/(\hbar\alpha)\ge0$ and $p=e^{-2\pi\delta}\in(0,1]$, the Landau-Zener probability of a single passage. The Stokes phase is

$$
\varphi_S=\frac{\pi}{4}+\delta(\ln\delta-1)+\arg\Gamma(1-i\delta),
$$

with $\varphi_S=\pi/4$ at $\delta=0$, where $\arg\Gamma(1-i\delta)$ is the continuous branch vanishing at $\delta=0$; set $\tilde\varphi_S=\varphi_S-\pi/2$. In the adiabatic basis (upper, lower adiabatic state) a forward passage through the crossing acts by the unitary matrix

$$
N=\begin{pmatrix}\sqrt{1-p}\,e^{-i\tilde\varphi_S} & -\sqrt{p}\\ \sqrt{p} & \sqrt{1-p}\,e^{i\tilde\varphi_S}\end{pmatrix},
$$

and the reverse passage through the same crossing acts by its transpose $N^{T}$.

**Double passage.** Let the system pass the crossing forward at time $t_1$ and backward at time $t_2>t_1$, and between the passages evolve adiabatically on the adiabatic energies $E_-(t)<\,E_+(t)$, which acts by $U=\mathrm{diag}(e^{-i\zeta},e^{i\zeta})$ up to a common phase, where

$$
\zeta=\frac{1}{2\hbar}\int_{t_1}^{t_2}\bigl(E_+(t)-E_-(t)\bigr)\,dt .
$$

If the system starts in the lower adiabatic state, the probability of ending in the upper adiabatic state after the evolution $N^{T}UN$ is

$$
P=4p(1-p)\sin^2\Phi_{\mathrm{St}},\qquad \Phi_{\mathrm{St}}=\zeta+\tilde\varphi_S .
$$

In particular $0\le P\le 4p(1-p)\le 1$, $P=0$ when $p=1$, and $P=1$ holds iff $p=1/2$ and $\Phi_{\mathrm{St}}\in\pi/2+\pi\mathbb{Z}$. The Stokes phase interpolates between $\varphi_S\to\pi/4$ as $\delta\to0$ (sudden limit) and $\varphi_S\to0$ as $\delta\to\infty$ (adiabatic limit).

## Context

Stueckelberg oscillations explain interference structure in atom-atom and ion-atom collision cross sections, where a molecular system traverses a crossing on the way in and on the way out, and they underlie Landau-Zener-Stueckelberg interferometry in driven two-level systems.

## Depends on

- [Landau-Zener Nonadiabatic Transition Theorem](landau-zener-transition-formula.md)

## Proof depends on

- [Landau-Zener Nonadiabatic Transition Theorem](landau-zener-transition-formula.md)

## Expansion

The identity is a direct matrix computation: applying $N$, then $U$, then $N^{T}$ to the lower state $(0,1)^{T}$ gives upper (first-component) amplitude $2i\sqrt{p(1-p)}\,\sin(\zeta+\tilde\varphi_S)$ up to a unimodular factor. The substantive part is the justification of the adiabatic-impulse model: the moduli of the entries of $N$ come from the Landau-Zener theorem, and the phase $\tilde\varphi_S$ comes from comparing the exact parabolic-cylinder solution with the adiabatic WKB phases on both sides of the crossing, using Stirling's asymptotics for $\arg\Gamma(1-i\delta)$. Transposition for the reverse passage follows from time-reversal symmetry of the real-symmetric crossing Hamiltonian. Prerequisites include the Landau-Zener connection matrix including phases, the limits of $\arg\Gamma$, and an error bound showing that well-separated passages compose up to errors vanishing in the adiabatic-impulse regime.

## Sources

- [S. N. Shevchenko, S. Ashhab, F. Nori, Landau-Zener-Stuckelberg interferometry, Phys. Rep. 492, 1-30 (2010)](https://doi.org/10.1016/j.physrep.2010.03.002)
- [E. E. Nikitin, S. Ya. Umanskii, Theory of Slow Atomic Collisions, Springer (1984), Ch. 7](https://doi.org/10.1007/978-3-642-82045-8)
