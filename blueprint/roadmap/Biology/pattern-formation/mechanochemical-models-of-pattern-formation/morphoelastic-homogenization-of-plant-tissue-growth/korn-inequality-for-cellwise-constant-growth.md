# Korn inequality for cellwise-constant growth

This page gives a Korn-type inequality on the periodic cell-wall domain of a plant tissue. In it, the symmetric gradient is multiplied on the right by a tensor that is constant on each cell, like the growth tensor of morphoelastic growth models. The question is when this twisted symmetric gradient controls the full $H^1$ norm with a constant independent of the cell size.

**Setting.** A plant tissue occupies a bounded domain $\Omega\subset\mathbb R^d$ ($d=2,3$; Lipschitz convex or $C^{1,\tilde\gamma}$ with $\tilde\gamma\in(0,1)$) in the reference configuration. Its periodic microstructure at scale $\delta>0$ is built from a unit cell $Y=\{\sum_{j=1}^d s_jb_j:\ s\in(0,1)^d\}$ spanned by basis vectors $b_1,\dots,b_d$. The unit cell contains the cell interiors $Y_c\subset Y$, which are finitely many subdomains separated from each other and from the edges of $Y$, with Lipschitz boundary $\Gamma=\partial Y_c$. It also contains the wall part $Y_w=Y\setminus\overline Y_c$. Let $\Xi=\{\sum_jk_jb_j:\ k\in\mathbb Z^d\}$ be the lattice. Let $\Xi_\delta$ be the set of $\xi\in\Xi$ with $\delta(\overline Y+\xi)\subset\overline\Omega$ and $\operatorname{dist}(\delta(\overline Y_c+\xi),\partial\Omega)\ge\kappa\delta$, for a fixed $\kappa>0$. The cell walls and middle lamellae form the domain $\Omega^\delta=\Omega\setminus\bigcup_{\xi\in\Xi_\delta}\delta(\overline Y_c+\xi)$, which is made of translates of $\delta Y_w$. A cell is a set $\delta(Y+\xi)\cap\Omega$ with $\xi\in\Xi$, and $N$ is the outward unit normal. On a part $\Gamma_D\subset\partial\Omega$ of the boundary, the displacement satisfies either the clamped condition $\mathbf u=0$ or the sliding condition $\mathbf u\cdot N=0$. For a matrix $\mathbf A$, $\operatorname{sym}\mathbf A=\tfrac12(\mathbf A+\mathbf A^T)$.

**Solution space.** If $\Gamma_D\ne\varnothing$, let $\mathcal G$ be the symmetry group of $\Gamma_D$. It consists of at most one translation for $d=2$, and of at most two translations and at most one rotation for $d=3$, that leave $\Gamma_D$ invariant. Let $\mathcal G_\tau$ be the subspace of $\mathbb R^d$ spanned by its translations, and let $\{\boldsymbol\rho_1,\boldsymbol\rho_2\}$ be an orthonormal basis of the plane perpendicular to its rotation axis. Let $\hat{\mathbf u}$ be an extension of $\mathbf u$ from $\Omega^\delta$ into $\Omega$. Then

$$V_\delta=\{\mathbf u\in H^1(\Omega^\delta)^d:\ \mathbf u=0\text{ on }\Gamma_D\}\quad\text{(clamped condition on }\Gamma_D),$$

$$V_\delta=\Big\{\mathbf u\in H^1(\Omega^\delta)^d:\ \mathbf u\cdot N=0\text{ on }\Gamma_D,\ \int_{\Omega^\delta}\Pi_{\mathcal G_\tau}(\mathbf u)\,dx=0,\ \int_\Omega\boldsymbol\rho_1\cdot(\nabla\hat{\mathbf u}-\nabla\hat{\mathbf u}^T)\boldsymbol\rho_2\,dx=0\Big\}\quad\text{(sliding condition)},$$

where $\Pi_{\mathcal G_\tau}$ is the projection onto $\mathcal G_\tau$. If $\Gamma_D=\varnothing$,

$$V_\delta=\Big\{\mathbf u\in H^1(\Omega^\delta)^d:\ \int_{\Omega^\delta}\mathbf u\,dx=0,\ \int_\Omega(\partial_{x_j}\hat u_i-\partial_{x_i}\hat u_j)\,dx=0\text{ for }i\ne j\Big\}.$$

These normalisations remove the rigid motions compatible with the boundary condition. Without them, a nonzero constant $\mathbf u$ would make the right side of the inequality below vanish while its left side is positive.

Below, $\mathbf F$ is a $d\times d$ tensor field on $\Omega$, and $C(\mathbf F)$ is a constant that depends on $\mathbf F$.

**Lemma.** If $\mathbf F\in L^\infty$ is constant on each cell, $\det\mathbf F\ge1$ and all eigenvalues of $\mathbf F$ are at least $1$, then for $\mathbf u\in V_\delta$

$$\|\mathbf u\|^2_{L^2(\Omega^\delta)}+\|\nabla\mathbf u\|^2_{L^2(\Omega^\delta)}\le C(\mathbf F)\,\|\operatorname{sym}(\nabla\mathbf u\,\mathbf F^{-1})\|^2_{L^2(\Omega^\delta)},$$

with $C$ independent of $\delta$.

## Expansion

The source argues as follows. Because $\det\mathbf F\ge1$ and all eigenvalues of $\mathbf F$ are at least $1$, the reference domain sits inside the transformed (grown) configuration. So a cell-by-cell change of variables, together with the standard periodic extension operator from walls to whole cells, reduces the twisted Korn inequality to the classical one with $\delta$-uniform constants.

**Caveat.** The lemma is recorded here as the source states it, but its hypotheses as written do not suffice. Take $d=2$, $\Gamma_D=\varnothing$, $b_1=(1,-1)$, $b_2=(1,1)$, $\Omega=\{sb_1+tb_2:\ 0<s<1,\ 0<t<2\}$ and $\delta=1/n$. Let $\mathbf F=\begin{pmatrix}1&3\\0&2\end{pmatrix}$ where $t<1$ and $\mathbf F=\begin{pmatrix}2&0\\3&1\end{pmatrix}$ where $t>1$. Both matrices have determinant $2$ and eigenvalues $1$ and $2$, and $\mathbf F$ is constant on each cell. Let $\mathbf u(x)=\begin{pmatrix}0&-2\\1&3\end{pmatrix}x$ where $t<1$ and $\mathbf u(x)=\begin{pmatrix}3&1\\-2&0\end{pmatrix}x+(-6,6)$ where $t>1$, minus its mean over $\Omega^\delta$. This $\mathbf u$ is continuous, and it lies in $V_\delta$ with $\hat{\mathbf u}=\mathbf u$, because the two halves have equal area and opposite skew gradients. But $\nabla\mathbf u\,\mathbf F^{-1}=\pm\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ is skew, so the right side vanishes while $\nabla\mathbf u\ne0$. The cell-by-cell change of variables does not give one $H^1$ function on the transformed domain when $\mathbf F$ jumps between cells. For $\mathbf F=\mathbf I$ the inequality is the classical $\delta$-uniform Korn inequality on the periodic wall domain, which the source's argument uses.

This is Lemma 2.3 (Korn-type inequality) of the source, with the spaces $V_\delta$ of its Section 2.

## Sources

- A. Boudaoud, A. Kiss, M. Ptashnyk, *Multiscale modelling and analysis of growth of plant tissues*, arXiv:2302.08449 (2023), Lemma 2.3 (Section 2). <https://doi.org/10.48550/arXiv.2302.08449>
