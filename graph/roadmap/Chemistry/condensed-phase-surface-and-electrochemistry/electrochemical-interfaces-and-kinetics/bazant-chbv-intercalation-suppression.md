# Bazant Cahn–Hilliard–Butler–Volmer Suppression of Phase Separation

In a reaction-limited intercalation model with Butler–Volmer kinetics driven by a Cahn–Hilliard chemical potential, the homogeneous state under constant current has an explicit linear growth rate for each wavevector; if the exchange rate decreases with filling, spinodal modes are stabilized above an explicit critical current.

Let $\mathbb{T}^d_L=(\mathbb{R}/L\mathbb{Z})^d$ ($d\ge1$, $L>0$) and let $c(\mathbf x,t)\in(0,1)$ be the local filling fraction. Let $\mu_h\in C^2((0,1))$ (possibly non-monotone), $\kappa>0$, and $R_0\in C^1((0,1))$ with $R_0>0$. In dimensionless units, define the diffusional chemical potential and the reaction-limited dynamics

$$
\mu=\mu_h(c)-\kappa\Delta c,\qquad \partial_tc=2R_0(c)\sinh\!\left(\frac{\Phi(t)-\mu}{2}\right),
$$

where the driving $\Phi(t)$ is chosen so that the spatial mean of $\partial_tc$ equals a prescribed constant current $I>0$ (galvanostatic control). The homogeneous solution $\bar c(t)$ satisfies $\dot{\bar c}=I$. Linearizing about $\bar c(t)$ with perturbation $\delta(t)\cos(\mathbf k\cdot\mathbf x)$, $\mathbf k\in(2\pi/L)\mathbb{Z}^d\setminus\{0\}$, gives $\dot\delta=s_{\mathbf k}(t)\delta$ with

$$
s_{\mathbf k}=I\,(\ln R_0)'(\bar c)-\sqrt{R_0(\bar c)^2+I^2/4}\;\big(\mu_h'(\bar c)+\kappa|\mathbf k|^2\big).
$$

Fix $\bar c$ with $b:=\mu_h'(\bar c)+\kappa(2\pi/L)^2<0$ (the longest mode is spinodally unstable at equilibrium) and assume $a:=(\ln R_0)'(\bar c)<0$. Then $s_{\mathbf k}<0$ for all admissible $\mathbf k$ if and only if

$$
b>\frac{a\,I}{\sqrt{R_0(\bar c)^2+I^2/4}}.
$$

Consequently: if $b\le2a$, every current $I>0$ leaves the longest mode unstable; if $2a<b<0$, the homogeneous state is linearly stable at all admissible wavevectors exactly when $I>I_c$, where

$$
I_c=\frac{2|b|\,R_0(\bar c)}{\sqrt{4a^2-b^2}}.
$$

## Context

This is the mechanism by which driven insertion kinetics suppresses phase separation in battery nanoparticles such as LiFePO4, showing that a large enough current can force homogeneous filling inside the spinodal region.

## Depends on

None.

## Proof depends on

None.

## Expansion

The galvanostatic constraint fixes $\Phi$ along the homogeneous solution by $I=2R_0(\bar c)\sinh(\bar\eta/2)$ with $\bar\eta=\Phi-\mu_h(\bar c)>0$, and a zero-mean perturbation leaves $\Phi$ unchanged to first order. Linearizing, $\delta\mu=(\mu_h'(\bar c)+\kappa|\mathbf k|^2)\delta$ because $\Delta\cos(\mathbf k\cdot\mathbf x)=-|\mathbf k|^2\cos(\mathbf k\cdot\mathbf x)$, so $s_{\mathbf k}=2R_0'\sinh(\bar\eta/2)-R_0\cosh(\bar\eta/2)(\mu_h'+\kappa|\mathbf k|^2)$; substituting $2R_0\sinh(\bar\eta/2)=I$ and $\cosh=\sqrt{1+\sinh^2}$ gives the displayed formula. Since $s_{\mathbf k}$ decreases in $|\mathbf k|$, stability of all modes is stability of the longest one, which is the inequality. The map $I\mapsto aI/\sqrt{R_0^2+I^2/4}$ is strictly decreasing from $0$ toward $2a$ when $a<0$, so it crosses the level $b$ exactly once iff $2a<b<0$, and solving $a^2I^2=b^2(R_0^2+I^2/4)$ gives $I_c$. Prerequisites: Fourier analysis on the torus and a justification of the frozen-coefficient (instantaneous) stability criterion along the time-dependent base state $\bar c(t)$.

## Sources

- [P. Bai, D. A. Cogswell, M. Z. Bazant, Suppression of phase separation in LiFePO4 nanoparticles during battery discharge, Nano Lett. 11 (2011) 4890–4896](https://doi.org/10.1021/nl202764f)
- [M. Z. Bazant, Theory of chemical kinetics and charge transfer based on nonequilibrium thermodynamics, Acc. Chem. Res. 46 (2013) 1144–1160](https://doi.org/10.1021/ar300145c)
