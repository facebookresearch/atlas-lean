# Schreinemakers Phase-Diagram Rule

Around a nondegenerate invariant point of a system of $c$ components with $c+2$ phases, the univariant curves and divariant fields in the pressure–temperature plane follow Schreinemakers's geometric rules, including the Morey–Schreinemakers rule that no divariant field spans an angle of $\pi$ or more.

Let a system of $c\geq1$ components contain phases $1,\dots,c+2$ of fixed compositions $\mathbf{x}_k\in\mathbb{R}^c$, with molar Gibbs energies $G_k:\mathbb{R}^2\to\mathbb{R}$ of class $C^2$ in $(P,T)$. Define $V_k=\partial_PG_k$ and $S_k=-\partial_TG_k$. Suppose $(P_0,T_0)$ is an invariant point, so that some $\boldsymbol{\lambda}\in\mathbb{R}^c$ satisfies $G_k(P_0,T_0)=\boldsymbol{\lambda}\cdot\mathbf{x}_k$ for every $k$. Assume two nondegeneracy conditions:

- (N1) every $c$ of the vectors $\mathbf{x}_k$ are linearly independent;
- (N2) the linear map $\boldsymbol{\nu}\mapsto\left(\sum_k\nu_kV_k,\sum_k\nu_kS_k\right)$, evaluated at $(P_0,T_0)$, is injective on the reaction space

    $$\mathcal{R}=\left\{\boldsymbol{\nu}\in\mathbb{R}^{c+2}:\sum_k\nu_k\mathbf{x}_k=\mathbf{0}\right\}.$$

Then $\dim\mathcal{R}=2$. For each $i$ there is, up to scaling, a unique nonzero reaction $\boldsymbol{\nu}^{(i)}\in\mathcal{R}$ with $\nu^{(i)}_i=0$, and all its other coefficients are nonzero. Say that phases coexist at $p=(P,T)$ when there is one $\boldsymbol{\mu}\in\mathbb{R}^c$ with $G_k(p)=\boldsymbol{\mu}\cdot\mathbf{x}_k$ for each of those phases. For some open neighborhood $U$ of $(P_0,T_0)$ and some $\varepsilon>0$, the following hold.

1. In $U$ the set where the $c+1$ phases other than $i$ coexist is the zero set of $\Delta G^{(i)}=\sum_k\nu^{(i)}_kG_k$. This entire set, the univariant curve $(i)$, is the image of a regular $C^2$ embedding $\gamma_i:(-\varepsilon,\varepsilon)\to U$ with $\gamma_i(0)=(P_0,T_0)$. Along this curve, write $\Delta V^{(i)}=\sum_k\nu^{(i)}_k V_k$ and $\Delta S^{(i)}=\sum_k\nu^{(i)}_k S_k$. Where $\Delta V^{(i)}\ne 0$, the temperature derivative $T'$ along the parametrization is nonzero and the Clapeyron slope is

    $$\frac{dP}{dT}=\frac{P'}{T'}=\frac{\Delta S^{(i)}}{\Delta V^{(i)}}.$$

    Where $\Delta V^{(i)}=0$, one has $\Delta S^{(i)}\ne 0$ and $T'=0$. The $c+2$ tangent lines at $(P_0,T_0)$ are pairwise distinct.

2. The point $(P_0,T_0)$ splits curve $(i)$ into two half-curves tangent to opposite rays. On the stable half ($t>0$ in $\gamma_i(t)$), the coexisting phases satisfy $G_i>\boldsymbol{\mu}\cdot\mathbf{x}_i$ for their common chemical-potential vector $\boldsymbol{\mu}$, so phase $i$ is metastable. On the metastable extension ($t<0$), $G_i<\boldsymbol{\mu}\cdot\mathbf{x}_i$, so phase $i$ is a stable phase there and the $(i)$ reaction is metastable.

3. For each pair $i\ne j$, the assemblage of the $c$ phases other than $i$ and $j$ is stable exactly on a nonempty open sector bounded by the stable halves of curves $(i)$ and $(j)$, up to curvilinear deformation. Stability means that the $c$ phases coexist and that $G_k>\boldsymbol{\mu}\cdot\mathbf{x}_k$ for both $k=i,j$ with the same $\boldsymbol{\mu}$. The opening angle, measured between $\gamma_i'(0)$ and $\gamma_j'(0)$ in the Euclidean plane, is strictly less than $\pi$.

    Precisely, for some $0<\delta<\varepsilon$ there is a $C^2$ diffeomorphism $\Phi$ from $(-\delta,\delta)^2$ onto an open neighborhood of $(P_0,T_0)$ in $U$. It satisfies $\Phi(s,0)=\gamma_i(s)$ and $\Phi(0,t)=\gamma_j(t)$, and the assemblage is stable at $\Phi(s,t)$ if and only if $s>0$ and $t>0$.

## Sources

- F. A. H. Schreinemakers, In-, mono- and divariant equilibria. I, *Proceedings of the Section of Sciences, Koninklijke Akademie van Wetenschappen te Amsterdam* 18 (1915), the paper beginning on p. 116, the first of the series (1915-1925), for the arrangement of the univariant curves and divariant fields about an invariant point of $c+2$ phases in items 1-3 (not read; unverified).
- E-an Zen, Construction of Pressure-Temperature Diagrams for Multicomponent Systems After the Method of Schreinemakers: A Geometric Approach, U.S. Geological Survey Bulletin 1225 (1966), [DOI:10.3133/b1225](https://doi.org/10.3133/b1225), pp. 10-11, the Morey–Schreinemakers rule that the divariant field between two univariant curves lies in a sector of less than $180^\circ$, and the stable part and metastable extension of each univariant curve, and p. 17, the Clapeyron slopes, for items 1-3.
