# Legendre-transform thermodynamic potentials: Helmholtz energy, enthalpy and Gibbs energy

Taking partial Legendre–Fenchel transforms of the convex internal energy $U(S, V, N)$ with respect to entropy $S$ and volume $V$ defines the Helmholtz free energy $F(T, V, N)$, enthalpy $H(S, P, N)$, and Gibbs free energy $G(T, P, N)$ with exact first-order differential identities.

Let $U(S, V, N)$ be the differentiable convex internal-energy fundamental relation of a simple single-component thermodynamic system on an open convex domain in $(S, V, N) \in \mathbb{R} \times (0, \infty)^2$, with temperature $T = (\partial U/\partial S)_{V,N} > 0$, pressure $P = -(\partial U/\partial V)_{S,N} > 0$, and chemical potential $\mu = (\partial U/\partial N)_{S,V}$ obeying the first law $dU = T\,dS - P\,dV + \mu\,dN$.

In the physics sign convention for partial Legendre–Fenchel transforms (taking infima over replaced extensive variables):

**1. Helmholtz free energy $F(T, V, N)$** (conjugating $S \leftrightarrow T$):

$$
F(T, V, N) = \inf_S \big(U(S, V, N) - T S\big) = U - T S, \qquad dF = -S\,dT - P\,dV + \mu\,dN.
$$

**2. Enthalpy $H(S, P, N)$** (conjugating $V \leftrightarrow -P$):

$$
H(S, P, N) = \inf_V \big(U(S, V, N) + P V\big) = U + P V, \qquad dH = T\,dS + V\,dP + \mu\,dN.
$$

**3. Gibbs free energy $G(T, P, N)$** (conjugating $(S, V) \leftrightarrow (T, -P)$):

$$
G(T, P, N) = \inf_{S, V} \big(U(S, V, N) - T S + P V\big) = U - T S + P V, \qquad dG = -S\,dT + V\,dP + \mu\,dN.
$$

When $U$ is strictly convex and $C^2$ in $(S, V)$ and $(T, -P)$ lies in the range of $\nabla_{(S,V)} U$, each infimum is uniquely attained where $\partial_S U = T$ and $\partial_V U = -P$, and the inverse Legendre transform recovers $U$ as $\sup_T(F + TS) = \sup_P(H - PV) = \sup_{T,P}(G + TS - PV)$.

## Context

Connects the convex-analytic Fenchel conjugate directly to the three classical thermodynamic potentials used at constant $(T, V)$, constant $(S, P)$, and constant $(T, P)$ respectively.

## Depends on

- [Equilibrium postulates for the entropy](../../../Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/fundamental-relation.md)
- [First law along a differentiable curve of states](../../../Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/first-law.md)
- [Fenchel conjugate](../../../Analysis/convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-conj.md)
- [Gibbs Energy Differential](../../../EarthScience/not-yet-classified/gibbs-energy-differential.md)

## Proof depends on

None.

## Expansion

Note that $-F(T, V, N) = U^*(T; V, N)$ is the standard convex Fenchel conjugate of $S \mapsto U(S, V, N)$, and $-H(S, P, N) = U^*(-P; S, N)$ is the conjugate in $V$. At a smooth interior minimizer $(S^*, V^*)$, the envelope theorem cancels the implicit derivatives of $(S^*, V^*)$ and produces the exact differentials $dF, dH, dG$.

## Sources

- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 5, Sections 5.1–5.3, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
- R. K. P. Zia, E. F. Redish and S. R. McKay, "Making sense of the Legendre transform", *American Journal of Physics* 77, 614–622 (2009), [doi.org](https://doi.org/10.1119/1.3119512).
