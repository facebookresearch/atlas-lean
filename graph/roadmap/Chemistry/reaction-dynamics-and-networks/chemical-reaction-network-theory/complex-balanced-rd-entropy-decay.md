# Desvillettes–Fellner–Tang Trend to Equilibrium for Complex-Balanced Reaction-Diffusion

For reaction-diffusion systems arising from complex-balanced mass-action networks with positive diffusion on a bounded domain, an entropy–entropy-dissipation inequality holds; without boundary equilibria every trajectory converges exponentially fast to the unique complex-balanced equilibrium of its class.

Let $\Omega\subset\mathbb{R}^N$ be a bounded domain with smooth boundary and outward normal $\nu$, and let a complex-balanced mass-action network on $n$ species have reactions $y_r\to y'_r$ $(r=1,\dots,R)$, rate constants $\kappa_r>0$, stoichiometric subspace $S$, and reaction terms $f(c)=\sum_r\kappa_rc^{y_r}(y'_r-y_r)$. For diffusion coefficients $d_1,\dots,d_n>0$ consider

$$
\partial_tc_i-d_i\Delta c_i=f_i(c)\ \text{ in }(0,\infty)\times\Omega,\qquad\nabla c_i\cdot\nu=0\ \text{ on }(0,\infty)\times\partial\Omega,\qquad c_i(0,\cdot)=c_{i,0}\ge 0 .
$$

Let $Q\in\mathbb{R}^{(n-\dim S)\times n}$ have rows forming a basis of $S^{\perp}$; the averages satisfy $Q\,\frac{1}{|\Omega|}\int_\Omega c(t,x)\,dx=M$ for all $t$, where $M=Q\,\frac{1}{|\Omega|}\int_\Omega c_0\,dx$. Assume the class $\{z\in\mathbb{R}^n_{\ge 0}:Qz=M\}$ meets $\mathbb{R}^n_{>0}$, and let $c_\infty\in\mathbb{R}^n_{>0}$ be its unique complex-balanced equilibrium. The system has no boundary equilibria if this class contains no zero of $f$ on the boundary of $\mathbb{R}^n_{\ge 0}$. The relative entropy is

$$
E(c\,|\,c_\infty)=\sum_{i=1}^{n}\int_\Omega\Bigl(c_i\ln\frac{c_i}{c_{i,\infty}}-c_i+c_{i,\infty}\Bigr)dx .
$$

The entropy dissipation is

$$
D(c)=\sum_{i=1}^{n}d_i\int_\Omega\frac{|\nabla c_i|^{2}}{c_i}\,dx+\sum_{r=1}^{R}\kappa_r\,c_\infty^{y_r}\int_\Omega\Psi\Bigl(\frac{c^{y_r}}{c_\infty^{y_r}},\frac{c^{y'_r}}{c_\infty^{y'_r}}\Bigr)dx,\qquad\Psi(a,b)=a\ln\frac{a}{b}-a+b ,
$$

and for sufficiently regular solutions $\frac{d}{dt}E(c\,|\,c_\infty)=-D(c)$, the reaction part being a sum of nonnegative terms because of complex balance.

**Theorem.** Assume the network is complex balanced, $d_i>0$ for all $i$, and the system has no boundary equilibria. Then there is $\lambda>0$, depending only on $\Omega$, the $d_i$, the $\kappa_r$ and $M$, such that $D(c)\ge\lambda E(c\,|\,c_\infty)$ for all nonnegative measurable $c$ with $Q\frac{1}{|\Omega|}\int_\Omega c\,dx=M$ and finite entropy. Consequently every global solution with nonnegative initial data of finite entropy that satisfies the entropy–entropy-dissipation law obeys

$$
E(c(t)\,|\,c_\infty)\le e^{-\lambda t}E(c_0\,|\,c_\infty),\qquad\sum_{i=1}^{n}\|c_i(t)-c_{i,\infty}\|_{L^1(\Omega)}^{2}\le C_{\mathrm{CKP}}\,e^{-\lambda t}E(c_0\,|\,c_\infty)
$$

for all $t\ge 0$, where $C_{\mathrm{CKP}}$ is the Csiszár–Kullback–Pinsker constant, depending on $M$, $c_\infty$ and $|\Omega|$. For a cyclic reaction network the source gives a constructive proof with an explicit value of $\lambda$.

## Context

This is a general quantitative trend-to-equilibrium theorem for spatially inhomogeneous chemistry: the entropy method, previously available for specific reversible reactions, is extended to every complex-balanced network free of boundary equilibria.

## Depends on

None.

## Proof depends on

None.

## Expansion

Complex balance gives $\sum_r\kappa_rc_\infty^{y_r}(b_r-a_r)=0$ for $a_r=c^{y_r}/c_\infty^{y_r}$ and $b_r=c^{y'_r}/c_\infty^{y'_r}$, which turns the reaction dissipation into the displayed sum of nonnegative $\Psi$ terms. The inequality $D\ge\lambda E$ is proved in two steps: the diffusive part and a logarithmic Sobolev inequality control the distance of $c$ from its spatial average, and a finite-dimensional inequality on averages, which uses the conservation laws and the absence of boundary equilibria, controls the distance of the average from $c_\infty$ by the reaction dissipation. Gronwall's lemma and the Csiszár–Kullback–Pinsker inequality then give the decay statements. Needed sub-lemmas: the complex-balance identity for the dissipation, the logarithmic Sobolev inequality on $\Omega$ with Neumann conditions, the finite-dimensional averaged inequality, and the Csiszár–Kullback–Pinsker inequality for the relative entropy.

## Sources

- L. Desvillettes, K. Fellner and B. Q. Tang, Trend to equilibrium for reaction-diffusion systems arising from complex balanced chemical reaction networks, SIAM J. Math. Anal. 49 (2017) 2666–2709, [doi:10.1137/16M1073935](https://doi.org/10.1137/16M1073935)
