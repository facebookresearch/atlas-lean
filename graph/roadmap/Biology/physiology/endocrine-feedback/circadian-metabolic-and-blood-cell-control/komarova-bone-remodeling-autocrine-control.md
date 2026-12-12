# Komarova bone-remodeling autocrine-control theorem

In Komarova's power-law model of bone remodeling, the positive osteoclast-osteoblast steady state is stable iff explicit trace and determinant conditions hold; as osteoclast autocrine effectiveness grows, an imaginary eigenvalue pair crosses transversally, giving a Hopf bifurcation when the Lyapunov coefficient is nonzero.

Let $x_1,x_2>0$ be osteoclast and osteoblast numbers with $\dot x_1=\alpha_1x_1^{g_{11}}x_2^{g_{21}}-\beta_1x_1$ and $\dot x_2=\alpha_2x_1^{g_{12}}x_2^{g_{22}}-\beta_2x_2$, where $\alpha_i,\beta_i>0$ and the real exponents satisfy $D:=(g_{11}-1)(g_{22}-1)-g_{12}g_{21}\ne0$.

**Theorem (Komarova, Smith, Dixon, Sims and Wahl, 2003).** Under the hypotheses above there is a unique positive steady state $(x_1^*,x_2^*)$, and the Jacobian there satisfies

$$
\operatorname{tr}J=\beta_1(g_{11}-1)+\beta_2(g_{22}-1),\qquad \det J=\beta_1\beta_2D .
$$

The steady state is hyperbolic and locally asymptotically stable iff $\operatorname{tr}J<0$ and $D>0$. If $D>0$ at $g_{11}^*=1+\beta_2(1-g_{22})/\beta_1$, then as $g_{11}$ crosses $g_{11}^*$ a pair of eigenvalues crosses the imaginary axis with speed $\beta_1/2\ne0$; if moreover the first Lyapunov coefficient is nonzero, a Hopf bifurcation produces an isolated periodic orbit of osteoclast and osteoblast numbers.

## Depends on

None.

## Proof depends on

- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)
- [Characteristic polynomial of an endomorphism of a free module of rank two](../../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/charpoly-of-finrank-eq-two.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Power-law model of osteoclast and osteoblast populations and its unique positive steady state from the log-linear equilibrium equations
2. Jacobian, trace and determinant in terms of the effectiveness exponents and removal rates
3. Hyperbolic stability conditions, the transversal crossing of an imaginary pair as g_11 varies, and the nondegeneracy needed for an isolated limit cycle

## Sources

- [S. V. Komarova, R. J. Smith, S. J. Dixon, S. M. Sims and L. M. Wahl, *Mathematical model predicts a critical role for osteoclast autocrine regulation in the control of bone remodeling*, Bone 33 (2003), 206-215](https://doi.org/10.1016/S8756-3282(03)00157-1)
