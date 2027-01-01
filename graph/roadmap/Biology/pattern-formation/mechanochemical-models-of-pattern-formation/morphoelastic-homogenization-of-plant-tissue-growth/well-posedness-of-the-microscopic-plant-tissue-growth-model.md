# Well-posedness of the microscopic morphoelastic model of plant tissue growth

**Model.** Let $d\in\{2,3\}$, $T>0$, $0<\delta_0\le1$, $\kappa,\eta,M>0$ and $0<\gamma<1$. A plant tissue occupies a nonempty bounded Lipschitz domain $\Omega\subset\mathbb R^d$, either convex or with $C^{1,\tilde\gamma}$ boundary for some $0<\tilde\gamma<1$. In the latter case the boundary is locally a graph of a $C^1$ function whose derivative is $\tilde\gamma$-Hölder.

A lattice basis $b_1,\ldots,b_d$ defines the open unit cell

$$
Y=\left\{\sum_i s_i b_i:0<s_i<1\right\}.
$$

The cell interiors are finitely many nonempty bounded Lipschitz domains with pairwise disjoint closures contained in $Y$. Write their union as $Y_c$ and let $Y_w=Y\setminus\overline{Y_c}$ be connected. For $0<\delta\le\delta_0$, remove exactly the translated cell interiors whose complete open cell lies in $\Omega$ and whose closed interiors are separated from $\partial\Omega$ by at least $\kappa\delta$. The remaining wall domain $\Omega^\delta$ is assumed connected and bounded Lipschitz, with $\partial\Omega\subset\partial\Omega^\delta$. Its interior boundary is $\Gamma^\delta=\partial\Omega^\delta\setminus\partial\Omega$.

The cell containing $x$ is determined by the integer parts of the lattice coordinates of $x/\delta$. Its averaging region is the intersection of $\Omega$ with the translated copy of $\delta Y_w$ in that cell. This region has positive volume for almost every $x\in\Omega^\delta$. The unit outward normal $N^\delta$ is measurable, agrees with the outer normal $N_0$ on $\partial\Omega$, and satisfies the Gauss identity

$$
\int_{\Omega^\delta}\partial_{x_i}\phi\,dx
=\int_{\partial\Omega^\delta}\phi N_i^\delta\,dS
$$

for every smooth compactly supported $\phi$.

The walls are linearly elastic in the elastic strain

$$
\boldsymbol\varepsilon^{\rm el}(\nabla\mathbf u,\mathbf F_g^{-1})
=\operatorname{sym}(\nabla\mathbf u\,\mathbf F_g^{-1})
+\operatorname{sym}(\mathbf F_g^{-1})-\mathbf I,
\qquad
\mathbf S_\delta=\mathbb E(x,x/\delta)\boldsymbol\varepsilon^{\rm el}.
$$

The pressure is

$$
P^\delta(t,x)=P_1(t,x)+\delta P_2(t,x,x/\delta).
$$

Growth uses either the cell-wall average of $\mathbf S_\delta$ or the cell-wall average of $\boldsymbol\varepsilon^{\rm el}$. For a symmetric threshold tensor $\boldsymbol\tau$, let

$$
\widetilde G^\delta
=\eta\left[\fint_{\text{cell wall}}\mathbf S_\delta\,dx-\boldsymbol\tau\right]_+
$$

in the stress-driven case, and replace $\mathbf S_\delta$ by $\boldsymbol\varepsilon^{\rm el}$ in the strain-driven case. Here $[\cdot]_+$ denotes the spectral positive part. Define

$$
G^\delta_{ij}=\max\{-M,\min\{M,\widetilde G^\delta_{ij}\}\}.
$$

**Solution space.** The Dirichlet boundary $\Gamma_D$ is a closed measurable subset of $\partial\Omega$, either empty or of positive surface measure. Let $\Gamma_N=\partial\Omega\setminus\Gamma_D$. When $\Gamma_D\ne\varnothing$, let

$$
A=\{a\in\mathbb R^d:a\cdot N_0=0\text{ almost everywhere on }\Gamma_D\},
$$

and

$$
R=\{B:B^T=-B,\ \exists a\in\mathbb R^d,\ (a+Bx)\cdot N_0(x)=0
\text{ almost everywhere on }\Gamma_D\}.
$$

Assume $\dim A\le d-1$, $R=\{0\}$ for $d=2$, and $\dim R\le1$ for $d=3$.

Displacements have Sobolev extensions $\hat{\mathbf u}\in H^1(\Omega)^d$ agreeing with $\mathbf u\in H^1(\Omega^\delta)^d$ almost everywhere on $\Omega^\delta$, and Sobolev boundary traces. For the clamped condition,

$$
V_\delta=\{\mathbf u\in H^1(\Omega^\delta)^d:
\mathbf u=0\text{ on }\Gamma_D\}.
$$

For the sliding condition,

$$
V_\delta=\left\{\mathbf u\in H^1(\Omega^\delta)^d:
\begin{array}{l}
\mathbf u\cdot N^\delta=0\text{ on }\Gamma_D,\\
\displaystyle\int_{\Omega^\delta}\mathbf u\cdot a\,dx=0\quad(a\in A),\\
\displaystyle\int_\Omega(\nabla\hat{\mathbf u}-\nabla\hat{\mathbf u}^T):B\,dx=0
\quad(B\in R)
\end{array}\right\}.
$$

When $\Gamma_D=\varnothing$,

$$
V_\delta=\left\{\mathbf u\in H^1(\Omega^\delta)^d:
\int_{\Omega^\delta}\mathbf u\,dx=0,\quad
\int_\Omega(\partial_{x_j}\hat u_i-\partial_{x_i}\hat u_j)\,dx=0
\text{ for }i\ne j\right\}.
$$

Use the norm

$$
\|\mathbf u\|_{V_\delta}
=\|\mathbf u\|_{L^2(\Omega^\delta)}
+\|\nabla\mathbf u\|_{L^2(\Omega^\delta)}.
$$

All matrix norms below are operator norms.

**Assumptions.** The elasticity tensor is $Y$-periodic in its second variable, measurable along each map $x\mapsto(x,x/\delta)$, and $\gamma$-Hölder on $\overline\Omega$ with values in $L^\infty(Y)$. It has minor and major symmetries and there are constants $\alpha_1,\alpha_2>0$ such that, for every symmetric matrix $B$,

$$
\alpha_1(B:B)\le(\mathbb E(x,y)B):B\le\alpha_2(B:B)
\qquad(x\in\overline\Omega,\ y\in\mathbb R^d).
$$

The traction satisfies $\mathbf f\in C^\gamma([0,T]\times\partial\Omega)$. For every $t\in[0,T]$, $P_1(t,\cdot)$ is $C^1$ on $\overline\Omega$, and for some $K$,

$$
|P_1(s,x)-P_1(t,x)|
+\|\nabla P_1(s,x)-\nabla P_1(t,x)\|
\le K|s-t|^\gamma
$$

for $s,t\in[0,T]$ and $x\in\overline\Omega$. Also,
$P_2\in C^\gamma([0,T]\times\overline\Omega\times\partial Y_c)$ and is $Y$-periodic in its last variable.

**Weak solution.** The displacement and its spatial gradient are measurable on $(0,T)\times\Omega^\delta$, and $\mathbf u^\delta\in L^2(0,T;V_\delta)$. The growth tensor $\mathbf F_{g,\delta}$ has weak time derivative $\partial_t\mathbf F_{g,\delta}$, is constant on each cell for almost every time, and satisfies

$$
\det\mathbf F_{g,\delta}>0,\qquad
\partial_t\mathbf F_{g,\delta}
=G^\delta\mathbf F_{g,\delta}
$$

almost everywhere. For every $1<q<\infty$,

$$
\lim_{t\downarrow0}\|\mathbf F_{g,\delta}(t)-\mathbf I\|_{L^q(\Omega^\delta)}=0.
$$

Its boundary value $\mathbf F_{g,\delta}^{\,b}$ is the interior average trace:

$$
\mathbf F_{g,\delta}^{\,b}(t,x)
=\lim_{r\downarrow0}
\fint_{B_r(x)\cap\Omega^\delta}\mathbf F_{g,\delta}(t,z)\,dz
$$

for almost every boundary point and almost every time.

Equilibrium is tested against the same normalized displacement space. With $J_g^\delta=\det\mathbf F_{g,\delta}$ and $J_g^{\delta,b}=\det\mathbf F_{g,\delta}^{\,b}$, for almost every time and every $\mathbf v\in V_\delta$,

$$
\begin{aligned}
\int_{\Omega^\delta}J_g^\delta\mathbf S_\delta:
(\nabla\mathbf v\,\mathbf F_{g,\delta}^{-1})\,dx
={}&-\int_{\Gamma^\delta}J_g^{\delta,b}P^\delta
(\mathbf F_{g,\delta}^{\,b})^{-T}N^\delta\cdot\mathbf v\,dS\\
&+\int_{\Gamma_N}J_g^{\delta,b}(\mathbf f\cdot\mathbf v)
\left|(\mathbf F_{g,\delta}^{\,b})^{-T}N^\delta\right|\,dS.
\end{aligned}
$$

All three integrands are integrable on their respective domains.

**Theorem.** Under these assumptions, for every $0<\delta\le\delta_0$ there is a unique weak solution, up to almost-everywhere equality of $(\mathbf u^\delta,\mathbf F_{g,\delta})$, with

$$
\mathbf u^\delta\in L^2(0,T;V_\delta),\qquad
\mathbf F_{g,\delta}\in
W^{1,\infty}(0,T;L^q(\Omega^\delta))
\cap L^\infty((0,T)\times\Omega^\delta)
$$

for every $1<q<\infty$, and $\partial_t\mathbf F_{g,\delta}\in L^\infty((0,T)\times\Omega^\delta)$. There are finite constants $C_q$, chosen independently of $\delta$, such that

$$
\|\mathbf u^\delta\|_{L^\infty(0,T;V_\delta)}
+\|\mathbf F_{g,\delta}\|_{L^\infty((0,T)\times\Omega^\delta)}
+\|\partial_t\mathbf F_{g,\delta}\|_{L^\infty((0,T)\times\Omega^\delta)}
+\|\mathbf F_{g,\delta}\|_{W^{1,\infty}(0,T;L^q(\Omega^\delta))}
\le C_q.
$$

The $W^{1,\infty}(0,T;L^q)$ norm is the sum of the time-essential-supremum $L^q$ norms of the tensor and its weak time derivative.

## Expansion

Because growth only enlarges cells ($\det\mathbf F_g\ge1$, eigenvalues $\ge1$, which the thresholded positive-part law preserves), the reference domain sits inside the grown configuration, and a cell-by-cell change of variables plus the standard periodic extension operator from walls to whole cells reduces the twisted Korn inequality to the classical one with $\delta$-uniform constants. The existence proof is a Banach fixed-point argument on the set of admissible growth tensors bounded by $\hat\kappa\ge e^{dMT}$: given $\tilde{\mathbf F}_g$, the elasticity problem is coercive by the Korn-type inequality and a scaled trace estimate $\delta\|v\|^2_{L^2(\Gamma^\delta)}\le C(\|v\|^2+\delta^2\|\nabla v\|^2)$ handles the turgor term; the truncated growth ODE then produces a new admissible $\mathbf F_g$, and the Lipschitz dependence of the cell-averaged stress or strain on $\mathbf F_g$ makes this map a contraction. The truncation by $M$ yields the uniform $L^\infty$ bound on $\partial_t\mathbf F_g$.

These are Lemma 2.3 (Korn-type inequality) and Theorem 2.4 (well-posedness) of the source, with the spaces $V_\delta$ of its Section 2.

## Remarks

The source's claims beyond the statement above. Lemma 2.3 of the source gives a Korn-type inequality: if $\mathbf F\in L^\infty$ is constant on each cell, $\det\mathbf F\ge1$ and all eigenvalues of $\mathbf F$ are at least $1$, then for $\mathbf u\in V_\delta$ one has $\|\mathbf u\|^2_{L^2(\Omega^\delta)}+\|\nabla\mathbf u\|^2_{L^2(\Omega^\delta)}\le C(\mathbf F)\,\|\operatorname{sym}(\nabla\mathbf u\,\mathbf F^{-1})\|^2_{L^2(\Omega^\delta)}$ with $C$ independent of $\delta$ (arXiv:2302.08449, Section 2, Lemma 2.3).

## Sources

- A. Boudaoud, A. Kiss, M. Ptashnyk, *Multiscale modelling and analysis of growth of plant tissues*, arXiv:2302.08449 (2023). <https://doi.org/10.48550/arXiv.2302.08449>
