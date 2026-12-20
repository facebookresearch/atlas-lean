# Two holomorphic corrections to the normal coordinate of a hypersurface

In coordinates $(z,w)\in\mathbb C^m\times\mathbb C$, let a smooth real hypersurface through zero be given by $\operatorname{Im}w=\varphi(z,\operatorname{Re}w)$ with $\varphi(0)=0$ and $d\varphi(0)=0$. Write the quadratic Taylor term of $\varphi(z,u)$ as

$$q(z)+2u\operatorname{Re}L(z)+au^2,$$

where $q$ is a real homogeneous quadratic polynomial in the real and imaginary parts of $z$, $L$ is complex linear, and $a\in\mathbb R$. There are unique complex matrices $A,C$ with $A^{\mathsf T}=A$ and $C^*=C$ such that

$$q(z)=2\operatorname{Re}(z^{\mathsf T}Az)+z^*Cz.$$

Keep $z$ fixed and make the following two changes, written from the new normal coordinate to the old one:

$$w=w_1+iaw_1^2+2iw_1L(z),\qquad w_1=W+2i z^{\mathsf T}Az.$$

Both changes are locally biholomorphic at zero with identity derivative there. In the resulting coordinates the graph is $\operatorname{Im}W=z^*Cz+E(z,\operatorname{Re}W)$, where $E$ and all its derivatives of orders one and two vanish at zero. This conclusion leaves the Hermitian matrix in the original tangential coordinates; it does not require diagonalizing it.

## Depends on

- [Real Hessian](../complex-hessian/real-hessian.md): the quadratic Taylor term is half the real Hessian on the diagonal; the tangential variables are real coordinates until they are grouped into conjugate pairs.
- [Linear map](../../../../Algebra/modules/linear-map.md): $L$ is linear over $\mathbb C$. The notation $z^{\mathsf T}$ means transpose without conjugation, and $z^*$ is conjugate transpose.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness of the graph and of the remainder is in the underlying real variables.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): a local biholomorphic coordinate change has both map and inverse complex differentiable on neighborhoods of the point.

## Proof depends on

- [Taylor's theorem with little-o remainder in several variables](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-is-little-o-multivariable.md): expand the smooth graph to degree three, absorbing the homogeneous cubic and its remainder into $O(3)$. Its mixed term in $u$ is $u$ times a real linear function of $z$, hence $2u\operatorname{Re}L(z)$ for some complex-linear $L$.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): substitute $x_j=(z_j+\bar z_j)/2$, $y_j=(z_j-\bar z_j)/(2i)$ in $q$. These are invertible linear substitutions in formal variables. Coefficients are determined by the function: a polynomial vanishing for all real $x_j,y_j$ is zero, by the one-variable root bound successively. In each pure block take the symmetric part of its coefficient matrix; the mixed monomials $\bar z_j z_k$ already have unique coefficients. Comparing $q$ with its conjugate makes the pure blocks conjugates of one another and gives $C_{jk}=\overline{C_{kj}}$.
- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md): each displayed polynomial map has identity derivative at zero, hence a local smooth inverse. The derivative of the inverse is the inverse of a complex-linear derivative and so is complex linear; the inverse is holomorphic.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): after the first change let $w_1=u_1+iv_1$. The coefficient of $v_1$ in the linearized graph equation is still nonzero, so solving it gives $v_1=O(2)$, with the same tangent plane. In the degree-two terms replace $\operatorname{Re}w$ by $u_1$. Subtracting $\operatorname{Im}(iaw_1^2+2iw_1L(z))$ from $au_1^2+2u_1\operatorname{Re}L(z)$ leaves $av_1^2+2v_1\operatorname{Im}L(z)$, which is $O(3)$ **on the graph**. Thus $v_1=q(z)+O(3)$. The second change subtracts exactly $2\operatorname{Re}(z^{\mathsf T}Az)$ from the right-hand side. Changing the real argument of the smooth cubic remainder by a quadratic term does not introduce any term of order below three.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=73), v4.5 (December 9, 2026), §2.3, proof of Lemma 2.3.9, pp. 73–74, especially (2.2)–(2.3) on p. 74. The symmetry, uniqueness and reality check for (2.2) is posed as an exercise in Exercise 2.3.14, p. 75. Lebl writes the first correction after a tangential linear change making $L(z)$ either $0$ or $z_1$; the displayed formula keeps $L$ in the original coordinates.
