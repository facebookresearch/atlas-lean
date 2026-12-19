# Viability kernel for the attained minimum-payoff safety game

In the attained formulation of the minimum-payoff safety game, let $L=\{\ell\ge 0\}$ and let $V$ denote the minimum over disturbance strategies of the maximum over controls of the smallest margin. For each $t\le 0$ the viability kernel is

$$
S(t)=\{x\in L:\forall\gamma\in\Gamma_t\ \exists u\in\mathcal U_t\ \forall s\in[t,0],\quad X^{u,\gamma[u]}_{x,t}(s)\in L\}.
$$

Then

$$
S(t)=\{x\in\mathbb R^n: V(x,t)\ge 0\}.
$$

The control may depend on the strategy. Choi et al. call the complement of $S(t)$ the backward reachable tube of the unsafe set. Here the safety test includes equality, including at the terminal time.

## Remarks

The source's claims beyond the statement above. Choi et al., §II-B, after (4), state that the minimum and maximum in (4) always exist because $U$ and $D$ are compact and convex, citing Altarovici, Bokanowski and Zidani (2013), and Proposition 1 states the equality for every $t\le 0$ with no attainment hypothesis. The statement above assumes the attained extrema instead.

Choi et al., §II-B, (5), give the following Hamilton–Jacobi–Isaacs variational inequality for $V$ in the viscosity sense, for $x\in\mathbb R^n$, $t<0$:

$$
\min\left\{\ell(x)-V(x,t),\ \partial_t V(x,t)+
\max_{u\in U}\min_{d\in D}\nabla_x V(x,t)\cdot f(x,u,d)\right\}=0,
\qquad V(x,0)=\ell(x).
$$

In §III, Definition 2 and Theorem 3, they identify the zero-discount barrier value with $V$ and assert Lipschitz continuity and uniqueness as a viscosity solution. Their Appendix, (27)–(28), at $\gamma=0$, tests the displayed minimum for nonnegativity at contact from above and nonpositivity at contact from below. In the first-order viscosity definition this uses the negative of the minimum as operator. The PDE characterization is separate from the attained-value equivalence above.

## Depends on

- [Nonanticipative disturbance strategies in a differential game](nonanticipative-disturbance-strategies.md)
- [Minimum-payoff safety value](minimum-payoff-safety-value.md)
- [Viscosity solution of a first-order equation](../../../../Analysis/partial-differential-equations/viscosity-solutions-of-hamilton-jacobi-equations/is-viscosity-solution.md)

## Proof depends on

## Sources

- J. J. Choi, D. Lee, K. Sreenath, C. J. Tomlin and S. L. Herbert, *Robust control barrier–value functions for safety-critical control*, [authors' version, arXiv:2104.02808v2](https://arxiv.org/pdf/2104.02808v2), §II-A–B, viability kernel after (2), (3)–(4), Proposition 1 and the paragraph following it; for the variational inequality, (5), §III, Definition 2 and Theorem 3, Appendix, (27)–(28). [IEEE CDC 2021 edition](https://doi.org/10.1109/CDC45484.2021.9683085) (not read; unverified).
