# Schreinemakers Phase-Diagram Rule

Around a nondegenerate invariant point of a system of $c$ components with $c+2$ phases, the univariant curves and divariant fields in the pressure–temperature plane follow Schreinemakers's geometric rules, including the Morey–Schreinemakers rule that no divariant field spans an angle of $\pi$ or more.

Let a system of $c\geq1$ components contain phases $1,\dots,c+2$ of fixed compositions $\mathbf{x}_k\in\mathbb{R}^c$, with molar Gibbs energies $G_k(P,T)$ of class $C^2$. Define $V_k=\partial_PG_k$ and $S_k=-\partial_TG_k$. Suppose $(P_0,T_0)$ is an invariant point, so that some $\boldsymbol{\lambda}\in\mathbb{R}^c$ satisfies $G_k(P_0,T_0)=\boldsymbol{\lambda}\cdot\mathbf{x}_k$ for every $k$. Assume two nondegeneracy conditions:

- (N1) every $c$ of the vectors $\mathbf{x}_k$ are linearly independent;
- (N2) the linear map $\boldsymbol{\nu}\mapsto\left(\sum_k\nu_kV_k,\sum_k\nu_kS_k\right)$, evaluated at $(P_0,T_0)$, is injective on the reaction space

    $$\mathcal{R}=\left\{\boldsymbol{\nu}\in\mathbb{R}^{c+2}:\sum_k\nu_k\mathbf{x}_k=\mathbf{0}\right\}.$$

Then $\dim\mathcal{R}=2$. For each $i$ there is, up to scaling, a unique reaction $\boldsymbol{\nu}^{(i)}\in\mathcal{R}$ with $\nu^{(i)}_i=0$, and all its other coefficients are nonzero. In a neighborhood of $(P_0,T_0)$ the following hold.

1. The set where the $c+1$ phases other than $i$ coexist is the zero set of $\Delta G^{(i)}=\sum_k\nu^{(i)}_kG_k$. This set, the univariant curve $(i)$, is a $C^2$ curve through $(P_0,T_0)$ with Clapeyron slope

    $$\frac{dP}{dT}=\frac{\sum_k\nu^{(i)}_kS_k}{\sum_k\nu^{(i)}_kV_k},$$

    and the $c+2$ tangent lines are pairwise distinct.

2. The point $(P_0,T_0)$ splits curve $(i)$ into two half-curves tangent to opposite rays. On the stable half, the coexisting phases satisfy $G_i>\boldsymbol{\mu}\cdot\mathbf{x}_i$ for their common chemical-potential vector $\boldsymbol{\mu}$, so phase $i$ is metastable. On the metastable extension, $G_i<\boldsymbol{\mu}\cdot\mathbf{x}_i$, so phase $i$ is a stable phase there and the $(i)$ reaction is metastable.

3. For each pair $i\neq{j}$, the assemblage of the $c$ phases other than $i$ and $j$ is stable exactly on a nonempty open sector bounded by the stable halves of curves $(i)$ and $(j)$, up to curvilinear deformation. The opening angle of this sector is strictly less than $\pi$.

## Depends on

- [Gibbs phase rule as a rank-nullity count](../../not-yet-classified/phase-rule/phase-rule-finrank.md)

## Proof depends on

- [Gibbs phase rule as a rank-nullity count](../../not-yet-classified/phase-rule/phase-rule-finrank.md)

## Sources

- F. A. H. Schreinemakers, In-, mono- and divariant equilibria. I, *Proceedings of the Section of Sciences, Koninklijke Akademie van Wetenschappen te Amsterdam* 18 (1915), the paper beginning on p. 116, the first of the series (1915-1925), for the arrangement of the univariant curves and divariant fields about an invariant point of $c+2$ phases in items 1-3 (not read; unverified).
- E-an Zen, Construction of Pressure-Temperature Diagrams for Multicomponent Systems After the Method of Schreinemakers: A Geometric Approach, U.S. Geological Survey Bulletin 1225 (1966), [DOI:10.3133/b1225](https://doi.org/10.3133/b1225), pp. 10-11, the Morey–Schreinemakers rule that the divariant field between two univariant curves lies in a sector of less than $180^\circ$, and the stable part and metastable extension of each univariant curve, and p. 17, the Clapeyron slopes, for items 1-3.
