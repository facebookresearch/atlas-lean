# Threshold dynamics of pulse vaccination in connected regions

This page is a goal and not yet a settled statement. It writes the threshold theorem in the notation of the [pulse vaccination model for connected regions](pulse-vaccination-model-for-connected-regions.md), with choices that have to be compared with the cited article; the Expansion lists them.

Take the model with the disease-free solution $\overline S(t)$, the matrices $F(t),V(t)$ and the reproduction number $R_e$ of that page. The initial values $S(0),I(0),R(0),G(0)$ are nonnegative, and if there is a pulse at time $0$, they are the values before it. Let $M(t)=F(t)-V(t)$, the $2N\times2N$ matrix of the linearized infected classes $(I,G)$. If all $\epsilon_{ij}$ vanish identically, the reservoirs do not act on people, and $M(t)$ stands for the first diagonal block of $F(t)-V(t)$ instead, the $N\times N$ matrix $\bigl(\overline S_i(t)\beta_{ij}(t)\bigr)-\operatorname{diag}(\mu_i+\gamma_i)+(k_{ij})$ of the class $I$.

1. There is exactly one solution for $t\ge0$. It is nonnegative, and there is a number $C$, the same for all initial values, with $\limsup_{t\to\infty}\sum_i(S_i+I_i+R_i+G_i)(t)\le C$.
2. If $R_e<1$, then $I(t)\to0$, $G(t)\to0$ and $S(t)-\overline S(t)\to0$ as $t\to\infty$ for every solution.
3. Let $R_e>1$, and suppose that (A1) holds: the matrix $M(\theta)$ is [irreducible](../../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/irreducible-matrix.md) for some $\theta\in[0,\tau)$. Then there is a $\delta>0$ with $\liminf_{t\to\infty}I_i(t)\ge\delta$ for all $i$ and for every solution in which infection is present at time $0$: $(I(0),G(0))\ne0$, and $I(0)\ne0$ if all $\epsilon_{ij}$ vanish identically.

In the last case pathogen in the reservoirs alone does not suffice, since $I(0)=0$ then gives $I\equiv0$ for every $G(0)$.

## Depends on

- [Pulse vaccination model for connected regions](pulse-vaccination-model-for-connected-regions.md)
- [The disease-free periodic solution with regional pulse vaccination](disease-free-periodic-solution-with-regional-pulses.md)
- [Irreducible matrix](../../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/irreducible-matrix.md)

## Proof depends on

The steps have no pages yet; see the Expansion.

## Expansion

First compare the statement with Theorems 1, 3 and 4 of the cited article, on these points:

- the matrix in (A1): the $2N\times2N$ matrix $F(\theta)-V(\theta)$, or its block for the class $I$;
- the condition on the initial values in Theorem 4. An earlier account of it asks for $\beta_{ij}I_j(0)>0$ or $\epsilon_{ij}G_j(0)>0$ for some $i,j$. The rates depend on time, and the time at which they are taken has to be read off. The condition on $I(0)$ and $G(0)$ in item 3 names no rates;
- the admitted initial values, whether some $S_i(0)>0$ is asked for, and the place of the time $0$ relative to the pulses;
- the convergence in Theorem 3, and whether it includes the class $R$.

Then a good expansion gives pages for:

- the existence, uniqueness, nonnegativity and ultimate boundedness of solutions;
- the threshold for the linearized infected system with jumps in $F$. The [periodic reproduction number and the Floquet multipliers](../../../reproduction-numbers/basic-reproduction-number-in-periodic-environments/periodic-reproduction-number-by-floquet-multipliers.md) treat continuous coefficients only, so that page proves neither this threshold nor items 2 and 3;
- the attraction to the disease-free periodic orbit for $R_e<1$, by comparison with this linear system;
- the uniform persistence for $R_e>1$, by uniform persistence theory for the Poincaré map.

## Sources

- Cameron Browne, Robert Smith?, Lydia Bourouiba, "From regional pulse vaccination to global disease eradication: insights from a mathematical model of Poliomyelitis", Journal of Mathematical Biology 71(1) (2015), 215–253, <https://doi.org/10.1007/s00285-014-0810-y>; arXiv version (2013), <https://doi.org/10.48550/arXiv.1309.0265>, to which the locators refer: Section 2 (Theorem 1), Section 4 (reproduction number) and Section 5 (Theorems 3 and 4).
