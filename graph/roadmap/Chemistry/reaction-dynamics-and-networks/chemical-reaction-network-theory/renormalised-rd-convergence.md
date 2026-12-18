# Fellner–Tang Convergence of Renormalised Solutions of Reaction-Diffusion Systems

For reaction-diffusion systems with homogeneous Neumann conditions whose reactions form a complex-balanced mass-action network without boundary equilibria, every renormalised solution converges exponentially in L1 to the complex-balanced equilibrium of its conservation class.

Let $\Omega\subset\mathbb{R}^N$ be a bounded domain with smooth boundary and outward normal $\nu$, and let a complex-balanced mass-action network on $n$ species have reactions $y_r\to y'_r$ $(r=1,\dots,R)$, rate constants $\kappa_r>0$, stoichiometric subspace $S$, and reaction terms $f(c)=\sum_r\kappa_rc^{y_r}(y'_r-y_r)$. For diffusion coefficients $d_1,\dots,d_n>0$ consider

$$
\partial_tc_i-d_i\Delta c_i=f_i(c)\ \text{ in }(0,\infty)\times\Omega,\qquad\nabla c_i\cdot\nu=0\ \text{ on }(0,\infty)\times\partial\Omega,\qquad c_i(0,\cdot)=c_{i,0}\ge 0 .
$$

Let $Q\in\mathbb{R}^{(n-\dim S)\times n}$ have rows forming a basis of $S^{\perp}$; the averages satisfy $Q\,\frac{1}{|\Omega|}\int_\Omega c(t,x)\,dx=M$ for all $t$, where $M=Q\,\frac{1}{|\Omega|}\int_\Omega c_0\,dx$. Assume the class $\{z\in\mathbb{R}^n_{\ge 0}:Qz=M\}$ meets $\mathbb{R}^n_{>0}$, and let $c_\infty\in\mathbb{R}^n_{>0}$ be its unique complex-balanced equilibrium. The system has no boundary equilibria if this class contains no zero of $f$ on the boundary of $\mathbb{R}^n_{\ge 0}$. The relative entropy is

$$
E(c\,|\,c_\infty)=\sum_{i=1}^{n}\int_\Omega\Bigl(c_i\ln\frac{c_i}{c_{i,\infty}}-c_i+c_{i,\infty}\Bigr)dx .
$$

Renormalised solutions are the global solution concept of the source for such systems with nonnegative initial data of finite entropy; they need not be bounded or even locally integrable in their reaction terms, but they satisfy the weak entropy–entropy-dissipation law along trajectories.

**Theorem.** Assume the network is complex balanced, $d_i>0$ for all $i$, $c_{i,0}\ge 0$ with $c_{i,0}\in L^1(\Omega)$ and $E(c_0\,|\,c_\infty)<\infty$, and the system has no boundary equilibria. Then there are constants $C>0$ and $\lambda>0$, depending on $\Omega$, $d_i$, $\kappa_r$, $M$ and $E(c_0\,|\,c_\infty)$, such that every renormalised solution $c$ satisfies

$$
\sum_{i=1}^{n}\|c_i(t)-c_{i,\infty}\|_{L^1(\Omega)}\le C\,e^{-\lambda t}\qquad\text{for all }t\ge 0 .
$$

The rate $\lambda$ is explicit up to a constant from a finite-dimensional inequality, which is proved by contradiction. If boundary equilibria are present, the same exponential convergence holds under an additional finite-dimensional inequality along the trajectory, expressing that the system produces too much entropy to remain near a boundary equilibrium for all time.

## Context

Renormalised solutions exist globally for chemical reaction-diffusion systems of arbitrary complexity, where classical or even weak solutions are not known to exist; this result shows that this weak solution concept still captures the thermodynamic trend to equilibrium with an exponential rate.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof uses the entropy method: an entropy–entropy-dissipation inequality bounds the dissipation, which combines the diffusive Fisher information and the reaction dissipation $\sum_r\kappa_rc_\infty^{y_r}\int_\Omega\Psi(c^{y_r}/c_\infty^{y_r},c^{y'_r}/c_\infty^{y'_r})\,dx$ with $\Psi(a,b)=a\ln(a/b)-a+b$, from below by a multiple of the relative entropy. Since renormalised solutions only satisfy the entropy law in a weak, integrated sense, one works with truncations and passes to the limit, then applies a Gronwall-type argument to the weak entropy inequality and the Csiszár–Kullback–Pinsker inequality to reach the $L^1$ norm. The finite-dimensional inequality on spatial averages, which uses the absence of boundary equilibria and compactness of the conservation class, is proved by contradiction. Needed sub-lemmas: the definition and weak entropy law of renormalised solutions, the logarithmic Sobolev and Poincaré-type inequalities for the diffusive part, the averaged finite-dimensional inequality, and the Csiszár–Kullback–Pinsker inequality.

## Sources

- K. Fellner and B. Q. Tang, Convergence to equilibrium of renormalised solutions to nonlinear chemical reaction-diffusion systems, Z. Angew. Math. Phys. 69 (2018) 54, [doi:10.1007/s00033-018-0948-3](https://doi.org/10.1007/s00033-018-0948-3)
