# Szabo–Schulten–Schulten First-Passage-Time Formula

For one-dimensional diffusion in a potential on an interval with a reflecting and an absorbing end, the mean first-passage time from an equilibrium start is an explicit double integral of the equilibrium density, and its inverse bounds the slowest relaxation rate from above.

Let $a < b$ be real, let $U\in C^1([a,b])$ be a potential and $D\in C^1([a,b])$ a diffusion coefficient with $D>0$ on $[a,b]$, and let $T>0$, $\beta=1/(k_BT)$. Let $p_{\mathrm{eq}}(x)=e^{-\beta U(x)}/\int_a^be^{-\beta U(y)}\,dy$ be the normalized equilibrium density on $[a,b]$. Consider the Smoluchowski equation

$$
\partial_tp=\partial_x\Bigl(D(x)\,p_{\mathrm{eq}}(x)\,\partial_x\frac{p}{p_{\mathrm{eq}}(x)}\Bigr)\quad\text{on }(a,b),
$$

with a reflecting (zero-flux) boundary at $a$ and an absorbing boundary $p(b,t)=0$ at $b$. Let $\mathcal{T}(x_0)$ be the mean first-passage time to $b$ starting from $x_0\in[a,b]$, and let $S(t)=\int_a^bp(x,t)\,dx$ be the survival probability for the initial density $p(\cdot,0)=p_{\mathrm{eq}}$.

Theorem.

1. $\mathcal{T}$ is the unique $C^2$ solution of $e^{\beta U}\bigl(De^{-\beta U}\mathcal{T}'\bigr)'=-1$ on $(a,b)$ with $\mathcal{T}'(a)=0$ and $\mathcal{T}(b)=0$, namely

    $$
    \mathcal{T}(x_0)=\int_{x_0}^{b}\frac{dx}{D(x)\,p_{\mathrm{eq}}(x)}\int_a^{x}p_{\mathrm{eq}}(y)\,dy .
    $$

2. The equilibrium-averaged mean first-passage time is

    $$
    \tau=\int_a^b\mathcal{T}(x_0)\,p_{\mathrm{eq}}(x_0)\,dx_0=\int_0^\infty S(t)\,dt=\int_a^b\frac{1}{D(x)\,p_{\mathrm{eq}}(x)}\Bigl(\int_a^xp_{\mathrm{eq}}(y)\,dy\Bigr)^2dx .
    $$

3. The Smoluchowski operator with these boundary conditions has purely discrete spectrum $0 < \lambda_1 < \lambda_2 < \cdots$, and $S(t)=\sum_{n\ge 1}c_ne^{-\lambda_nt}$ with $c_n\ge 0$ and $\sum_nc_n=1$. Consequently $\tau=\sum_nc_n/\lambda_n$, and the slowest relaxation rate satisfies $\lambda_1\le 1/\tau$, with $\tau\approx 1/\lambda_1$ when $c_1$ is close to 1, as for a high barrier separating the start from the sink.

## Context

The formula expresses diffusion-influenced reaction times by quadrature, avoiding the solution of the time-dependent problem, and is the standard tool for barrier-crossing times in one-dimensional free-energy profiles, protein folding coordinates and ligand escape. Its relation to the lowest eigenvalue links first-passage and spectral definitions of a rate.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 follows from the backward Kolmogorov equation for the exit time and two integrations of the self-adjoint ODE using the boundary conditions; uniqueness holds because the homogeneous problem has only the zero solution. Item 2 follows by Fubini: inserting item 1 and exchanging the order of integration turns $\int\mathcal{T}\,p_{\mathrm{eq}}$ into the stated square of the cumulative distribution, and $\int_0^\infty S\,dt$ equals $\int\mathcal{T}\,p_{\mathrm{eq}}$ because $S$ is the tail of the exit time from an equilibrium start. Item 3 uses that the operator is self-adjoint and negative in $L^2([a,b],p_{\mathrm{eq}}^{-1}dx)$ with compact resolvent (a regular Sturm–Liouville problem), so expanding $p_{\mathrm{eq}}$ in the orthonormal eigenbasis $\psi_n$ gives $c_n=\bigl(\int_a^b\psi_n\,dx\bigr)^2$ and Parseval's identity gives $\sum c_n=\int p_{\mathrm{eq}}\,dx=1$. Prerequisites are the backward equation for mean exit times of one-dimensional diffusions, regular Sturm–Liouville spectral theory with mixed boundary conditions, Parseval's identity in a weighted $L^2$ space, and termwise integration of the eigenfunction expansion.

## Sources

- A. Szabo, K. Schulten and Z. Schulten, First passage time approach to diffusion controlled reactions, J. Chem. Phys. 72 (1980) 4350–4357. [doi:10.1063/1.439715](https://doi.org/10.1063/1.439715)
