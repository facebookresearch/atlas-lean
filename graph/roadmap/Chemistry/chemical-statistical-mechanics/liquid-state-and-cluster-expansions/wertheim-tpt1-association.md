# Wertheim First-Order Thermodynamic Perturbation Theory for Associating Fluids

For molecules with singly bondable association sites, Wertheim's first-order perturbation theory gives the association free energy $\beta A_{\mathrm{assoc}}/N=\sum_a(\ln X_a-X_a/2+1/2)$, where the unbonded fractions $X_a$ solve mass-action equations.

Let molecules carry $M\ge1$ association sites labelled $a\in\{1,\dots,M\}$, at number density $\rho>0$ and inverse temperature $\beta>0$. Let $g_R$ be the reference-fluid pair correlation function and $f_{ab}=e^{-\beta\phi_{ab}}-1$ the site-site bonding Mayer function, and define the bond strengths

$$
\Delta_{ab}=\int g_R(\mathbf r_{12})\,\bigl\langle f_{ab}(1,2)\bigr\rangle_{\omega_1,\omega_2}\,d\mathbf r_{12},
$$

the average being over molecular orientations. Assume $\Delta_{ab}=\Delta_{ba}\in[0,\infty)$ and Wertheim's steric conditions: each site bonds to at most one other site, two molecules are linked by at most one bond, and bonded rings are neglected. First-order thermodynamic perturbation theory (TPT1) is the truncation of Wertheim's multi-density cluster expansion that keeps only single-bond diagrams evaluated with $g_R$.

**Theorem.** (i) The mass-action system

$$
X_a=\frac{1}{1+\rho\sum_{b=1}^M\Delta_{ab}X_b}\qquad(a=1,\dots,M)
$$

has a solution in $(0,1]^M$. (ii) For any such solution, the TPT1 association free energy per molecule is

$$
\frac{\beta A_{\mathrm{assoc}}}{N}=\sum_{a=1}^M\Bigl(\ln X_a-\frac{X_a}{2}+\frac12\Bigr).
$$

(iii) The solutions of (i) are exactly the critical points in $(0,\infty)^M$ of $\mathcal Q(X)=\sum_a(\ln X_a-X_a+1)-\frac{\rho}{2}\sum_{a,b}\Delta_{ab}X_aX_b$, and at each of them $\mathcal Q(X)$ equals the right-hand side of (ii).

## Context

This result is the foundation of the SAFT family of equations of state used throughout chemical engineering for water, alcohols, amines and polymers. It shows how saturation of strong, directional bonds can be treated exactly at first order in a cluster expansion.

## Depends on

None.

## Proof depends on

None.

## Expansion

Wertheim splits the one-body density by bonding state and resums the Mayer expansion so that steric incompatibility eliminates all diagrams with a doubly bonded site; at first order only single bonds dressed by $g_R$ survive, giving a free energy functional of the densities of molecules with prescribed unbonded sites whose stationarity is the mass-action law. Part (i) follows from Brouwer's fixed-point theorem, since the right-hand side maps $[0,1]^M$ continuously into $[\,(1+\rho\sum_b\Delta_{ab})^{-1},1\,]$. Parts (ii) and (iii) follow by computing $\partial\mathcal Q/\partial X_a=1/X_a-1-\rho\sum_b\Delta_{ab}X_b$ and substituting $\rho\sum_b\Delta_{ab}X_b=1/X_a-1$ into $\mathcal Q$. Prerequisites include a definition of the multi-density expansion and its first-order truncation, Brouwer's theorem on a box, and the algebraic evaluation.

## Sources

- [M. S. Wertheim, Fluids with highly directional attractive forces. I. Statistical thermodynamics, J. Stat. Phys. 35 (1984) 19-34](https://doi.org/10.1007/BF01017362)
- [M. S. Wertheim, Fluids with highly directional attractive forces. II. Thermodynamic perturbation theory and integral equations, J. Stat. Phys. 35 (1984) 35-47](https://doi.org/10.1007/BF01017363)
