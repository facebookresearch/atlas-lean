# Bourgault-Coudiere-Pierre well-posedness of the bidomain system

The bidomain system with unequal anisotropy ratios can be written with a nonnegative self-adjoint bidomain operator, and with FitzHugh-Nagumo kinetics it has a global weak solution for square-integrable data.

Let $\Omega\subset\mathbb{R}^d$, $d\le3$, be bounded, connected and Lipschitz, $M_i,M_e$ bounded symmetric uniformly positive definite tensors, $c_m,\chi>0$. Let $A$ be the operator on $L^2(\Omega)$ of the closed form $a(v,v)=\min\{\int(M_i\nabla u_i\cdot\nabla u_i+M_e\nabla u_e\cdot\nabla u_e):u_i-u_e=v\}$ on $H^1(\Omega)$, so that the bidomain system with Neumann conditions and $\int_\Omega u_e=0$ reads $\chi(c_m\partial_tv+I_{\mathrm{ion}}(v,w))+Av=\chi I_{\mathrm{app}}$, $\partial_tw=g(v,w)$, with $I_{\mathrm{ion}}(v,w)=kv(v-a)(v-1)+w$, $g(v,w)=\eta(v-\gamma w)$, $k,\eta,\gamma>0$, $0<a<1$, $I_{\mathrm{app}}\in L^2(0,T;L^2(\Omega))$ and $v_0,w_0\in L^2(\Omega)$.

**Theorem (Bourgault, Coudiere and Pierre, 2009).** Under the hypotheses above $A$ is nonnegative and self-adjoint with form domain $H^1(\Omega)$, and for every $T>0$ the system has a global weak solution with

$$
v\in L^2(0,T;H^1(\Omega))\cap L^4(\Omega\times(0,T))\cap C([0,T];L^2(\Omega)),\qquad w\in C([0,T];L^2(\Omega)),
$$

$v(0)=v_0$, $w(0)=w_0$, the equation for $v$ holding in $L^2(0,T;H^1(\Omega)')+L^{4/3}(\Omega\times(0,T))$.

## Depends on

- [Bidomain model of cardiac tissue](../tissue-models/bidomain-model.md)

## Proof depends on

- [Galerkin energy estimates, existence and uniqueness for linear parabolic PDEs](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/parabolic-galerkin-energy-estimates-and-existence.md)
- [Aubin–Lions–Simon compactness theorem](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/aubin-lions-simon-compactness.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bidomain operator as the nonnegative self-adjoint operator of the closed quadratic form obtained by minimizing intra- plus extracellular energy over splittings, on a connected domain with Neumann conditions
2. Galerkin approximation in the eigenbasis of the bidomain operator with energy estimates using the dissipative cubic FitzHugh-Nagumo term
3. Compactness by Aubin-Lions and passage to the limit giving a global weak solution

## Sources

- [Y. Bourgault, Y. Coudiere and C. Pierre, *Existence and uniqueness of the solution for the bidomain model used in cardiac electrophysiology*, Nonlinear Anal. Real World Appl. 10 (2009), 458-482](https://doi.org/10.1016/j.nonrwa.2007.10.007)
