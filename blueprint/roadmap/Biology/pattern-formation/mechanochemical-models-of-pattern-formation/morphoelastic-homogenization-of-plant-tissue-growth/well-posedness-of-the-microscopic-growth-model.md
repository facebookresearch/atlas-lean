# Well-posedness of the microscopic growth model

This page concerns the microscopic morphoelastic model of plant tissue growth at cell scale $\delta$. In it, quasi-static linear elasticity of the cell walls under turgor pressure is coupled to a thresholded growth law for a cellwise-constant growth tensor. The question is whether this coupled problem has a unique weak solution with bounds independent of $\delta$.

**Model.** A plant tissue occupies a bounded domain $\Omega\subset\mathbb R^d$ ($d=2,3$; Lipschitz convex or $C^{1,\tilde\gamma}$ with $\tilde\gamma\in(0,1)$) in the reference configuration. Its periodic microstructure at scale $\delta$ consists of cell walls and middle lamellae $\Omega^\delta$ (translates of a unit-cell wall domain $\delta Y_w$) surrounding cell interiors with boundaries $\Gamma^\delta$, on which the turgor pressure $P^\delta(t,x)=P_1(t,x)+\delta P_2(t,x,x/\delta)$ acts.

The unit cell is $Y=\{\sum_{j=1}^d s_jb_j:\ s\in(0,1)^d\}$, spanned by basis vectors $b_1,\dots,b_d$. It contains the cell interiors $Y_c\subset Y$, which are finitely many subdomains separated from each other and from the edges of $Y$, with Lipschitz boundary $\Gamma=\partial Y_c$. It also contains the wall part $Y_w=Y\setminus\overline Y_c$. Let $\Xi=\{\sum_jk_jb_j:\ k\in\mathbb Z^d\}$ be the lattice. Let $\Xi_\delta$ be the set of $\xi\in\Xi$ with $\delta(\overline Y+\xi)\subset\overline\Omega$ and $\operatorname{dist}(\delta(\overline Y_c+\xi),\partial\Omega)\ge\kappa\delta$, for a fixed $\kappa>0$. Then $\Omega^\delta=\Omega\setminus\bigcup_{\xi\in\Xi_\delta}\delta(\overline Y_c+\xi)$ and $\Gamma^\delta=\bigcup_{\xi\in\Xi_\delta}\delta(\Gamma+\xi)$. A cell is a set $\delta(Y+\xi)\cap\Omega$ with $\xi\in\Xi$.

The deformation gradient splits multiplicatively, $\mathbf F=\mathbf I+\nabla\mathbf u=\mathbf F_e\mathbf F_g$. Here $\mathbf u$ is the displacement, $\mathbf I$ is the identity, and $\mathbf F_e$ and $\mathbf F_g$ are the elastic and growth deformation gradients. With $\operatorname{sym}\mathbf A=\tfrac12(\mathbf A+\mathbf A^T)$, the walls are linearly elastic in the elastic strain

$$\boldsymbol\varepsilon^{\rm el}(\nabla\mathbf u,\mathbf F_g^{-1})=\operatorname{sym}(\nabla\mathbf u\,\mathbf F_g^{-1})+\operatorname{sym}(\mathbf F_g^{-1})-\mathbf I,\qquad \mathbf S_\delta=\mathbb E(x,x/\delta)\,\boldsymbol\varepsilon^{\rm el},$$

where $\mathbb E(x,y)$ is the elasticity tensor, $Y$-periodic in $y$. Let $N$ be the outward unit normal. The displacement $\mathbf u^\delta$ satisfies quasi-static equilibrium in the reference configuration,

$$-\operatorname{div}\big(J_g^\delta\,\mathbf S_\delta^T\,\mathbf F_{g,\delta}^{-T}\big)=0\ \text{ in }\Omega^\delta,\qquad J_g^\delta\,\mathbf S_\delta^T\mathbf F_{g,\delta}^{-T}N=-J_g^\delta P^\delta\,\mathbf F_{g,\delta}^{-T}N\ \text{ on }\Gamma^\delta,$$

with $J_g^\delta=\det\mathbf F_{g,\delta}$. A traction $\mathbf f$ acts on $\Gamma_N=\partial\Omega\setminus\Gamma_D$, in the form $J_g^\delta\mathbf S_\delta^T\mathbf F_{g,\delta}^{-T}N=J_g^\delta\,\mathbf f\,|\mathbf F_{g,\delta}^{-T}N|$. On $\Gamma_D\subset\partial\Omega$, either $\mathbf u^\delta=0$ (clamped condition) or a sliding condition holds. The sliding condition is $\mathbf u^\delta\cdot N=0$ with $\Pi_\tau(J_g^\delta\mathbf S_\delta^T\mathbf F_{g,\delta}^{-T}N)=0$, where $\Pi_\tau$ takes the tangential component. Growth on the time interval $(0,T)$ is driven by cell-averaged stress or strain above a threshold:

$$\partial_t\mathbf F_{g,\delta}=G^\delta(x,\nabla\mathbf u^\delta,\mathbf F_{g,\delta}^{-1})\,\mathbf F_{g,\delta},\qquad \mathbf F_{g,\delta}(0)=\mathbf I,$$

where $\tilde G^\delta=\eta_\sigma\big[\fint_{\text{cell}}\boldsymbol\sigma-\boldsymbol\tau_\sigma\big]_+$ (or the same with $\boldsymbol\varepsilon^{\rm el}$, an extensibility $\eta_\varepsilon$ and a strain threshold $\boldsymbol\tau_\varepsilon$). The average is taken over the wall part of the cell containing $x$, and $G^\delta$ truncates each entry of $\tilde G^\delta$ to $[-M,M]$, for a fixed $M>0$. Here $\boldsymbol\sigma=J_e^{-1}\mathbf F_e\mathbf S_\delta$ is the stress, with $\mathbf F_e=\mathbf F\mathbf F_{g,\delta}^{-1}$ and $J_e=\det\mathbf F_e$. The constant $\eta_\sigma$ is an extensibility, and $\boldsymbol\tau_\sigma$ is a threshold matrix. The positive part $[\mathbf A]_+=Q^T[D\mathbf A]^+Q$ keeps the positive parts of the eigenvalues of $\mathbf A$, where $Q$ is the rotation that diagonalises $\mathbf A$. Thus $\mathbf F_{g,\delta}$ is piecewise constant on cells.

**Solution space.** If $\Gamma_D\ne\varnothing$, let $\mathcal G$ be the symmetry group of $\Gamma_D$. It consists of at most one translation for $d=2$, and of at most two translations and at most one rotation for $d=3$, that leave $\Gamma_D$ invariant. Let $\mathcal G_\tau$ be the subspace of $\mathbb R^d$ spanned by its translations, and let $\{\boldsymbol\rho_1,\boldsymbol\rho_2\}$ be an orthonormal basis of the plane perpendicular to its rotation axis. Let $\hat{\mathbf u}$ be an extension of $\mathbf u$ from $\Omega^\delta$ into $\Omega$. Then

$$V_\delta=\{\mathbf u\in H^1(\Omega^\delta)^d:\ \mathbf u=0\text{ on }\Gamma_D\}\quad\text{(clamped condition on }\Gamma_D),$$

$$V_\delta=\Big\{\mathbf u\in H^1(\Omega^\delta)^d:\ \mathbf u\cdot N=0\text{ on }\Gamma_D,\ \int_{\Omega^\delta}\Pi_{\mathcal G_\tau}(\mathbf u)\,dx=0,\ \int_\Omega\boldsymbol\rho_1\cdot(\nabla\hat{\mathbf u}-\nabla\hat{\mathbf u}^T)\boldsymbol\rho_2\,dx=0\Big\}\quad\text{(sliding condition)},$$

where $\Pi_{\mathcal G_\tau}$ is the projection onto $\mathcal G_\tau$. If $\Gamma_D=\varnothing$,

$$V_\delta=\Big\{\mathbf u\in H^1(\Omega^\delta)^d:\ \int_{\Omega^\delta}\mathbf u\,dx=0,\ \int_\Omega(\partial_{x_j}\hat u_i-\partial_{x_i}\hat u_j)\,dx=0\text{ for }i\ne j\Big\}.$$

These normalisations remove the rigid motions compatible with the boundary condition. If $\Gamma_D$ is empty or carries the sliding condition, a solution plus such a motion would again be a solution. The space $V_\delta$ carries the norm of $H^1(\Omega^\delta)^d$. In the estimate below, $L^\infty$ means $L^\infty((0,T)\times\Omega^\delta)$ and $L^q$ means $L^q(\Omega^\delta)$.

**Assumptions.** For some $\gamma\in(0,1)$, $\mathbb E\in C^\gamma(\overline\Omega;L^\infty_{\rm per}(Y))$ is uniformly positive definite and bounded on symmetric matrices, with minor and major symmetries. Also $\mathbf f\in C^\gamma([0,T]\times\partial\Omega)$, $P_1\in C^\gamma([0,T];C^1(\overline\Omega))$ and $P_2\in C^\gamma([0,T]\times\overline\Omega\times\Gamma)$, where $P_2$ is $Y$-periodic in the last variable.

**Theorem.** Under these assumptions the microscopic problem has a unique weak solution $\mathbf u^\delta\in L^2(0,T;V_\delta)$, $\mathbf F_{g,\delta}\in W^{1,\infty}(0,T;L^q(\Omega^\delta))\cap L^\infty((0,T)\times\Omega^\delta)$ for every $q\in(1,\infty)$, and

$$\|\mathbf u^\delta\|_{L^\infty(0,T;V_\delta)}+\|\mathbf F_{g,\delta}\|_{L^\infty}+\|\partial_t\mathbf F_{g,\delta}\|_{L^\infty}+\|\mathbf F_{g,\delta}\|_{W^{1,\infty}(0,T;L^q)}\le C,$$

with $C$ independent of $\delta$.

## Expansion

Growth only enlarges cells: $\det\mathbf F_g\ge1$ and its eigenvalues are at least $1$, and the thresholded positive-part law preserves this. So the Korn-type inequality of [Korn inequality for cellwise-constant growth](korn-inequality-for-cellwise-constant-growth.md) holds for every admissible growth tensor, with $\delta$-uniform constants.

The existence proof is a Banach fixed-point argument on the set of admissible growth tensors bounded by $\hat\kappa\ge e^{dMT}$. Given $\tilde{\mathbf F}_g$, the elasticity problem is coercive by the Korn-type inequality. A scaled trace estimate $\delta\|v\|^2_{L^2(\Gamma^\delta)}\le C(\|v\|^2+\delta^2\|\nabla v\|^2)$ handles the turgor term. The truncated growth ODE then produces a new admissible $\mathbf F_g$. The Lipschitz dependence of the cell-averaged stress or strain on $\mathbf F_g$ makes this map a contraction. The truncation by $M$ yields the uniform $L^\infty$ bound on $\partial_t\mathbf F_g$.

This is Theorem 2.4 (well-posedness) of the source, with the spaces $V_\delta$ of its Section 2.

## Sources

- A. Boudaoud, A. Kiss, M. Ptashnyk, *Multiscale modelling and analysis of growth of plant tissues*, arXiv:2302.08449 (2023), Theorem 2.4 (Section 2). <https://doi.org/10.48550/arXiv.2302.08449>
