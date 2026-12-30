# Extended excess demand with a transfer plane

Consider a two-period real-asset economy with $s=|S|\ge2$, $1\le J<s$,
$n=L(1+s)$ commodities across nodes and a finite nonempty set of consumers with
strictly positive endowments. Take consumption sets $\mathbb R_+^n$ and continuous,
strictly increasing, strictly concave utilities. Fix a consumer $a$.

At strictly positive prices $p$ summing to one and a $J$-plane $M\subset\mathbb R^s$,
let $x_i(p,M)$ maximize utility on the pseudo-equilibrium budget $B_i(p,M)$ for
$i\ne a$. For $a$ use only $p\cdot(x_a-\omega_a)\le0$, without a transfer constraint.
Write $z(p,M)=\sum_i(x_i(p,M)-\omega_i)$ and let $Q$ be orthogonal projection
onto $D=\{u\in\mathbb R^n:\sum_h u_h=0\}$.

The extended excess-demand section on the open price simplex times the Grassmannian is

$$
(p,M)\longmapsto \big(Qz(p,M),(I-P_M)V(p_1)\big),
$$

where $P_M$ is orthogonal projection onto $M$ and $V$ is the matrix of state payoffs.
The second component has columns in $M^\perp$. To use a fixed target, define

$$
X=\{(p,M,B):p\in\Delta_{++}^{n-1},\ M\in\operatorname{Gr}(J,\mathbb R^s),\quad
 B\in\mathbb R^{s\times J},\ \operatorname{im} B\subseteq M\},\qquad
F(p,M,B)=\big(Qz(p,M),B-V(p_1)\big)\in D\times\mathbb R^{s\times J}.
$$

Only the date-one blocks of $p$ enter $V$.

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)
- [Pseudo-equilibrium of a real-asset incomplete-markets economy](real-asset-pseudo-equilibrium.md)
- [Real Grassmannian](../../../../Geometry/differential-geometry/differentiable-manifolds/standard-examples/smooth-structure-on-grassmannians/real-grassmannian.md)

## Proof depends on

None.

## Expansion

Check the relation between the two zero sets by eliminating $B$. Keep the distinguished
consumer's unrestricted present-value budget separate from all other budgets.

## Sources

For the economic setting see Darrell Duffie and Wayne Shafer, “Equilibrium in incomplete
markets: I. A basic model of generic existence”, DOI 10.1016/0304-4068(85)90004-7.
The auxiliary map here uses an extra matrix variable.
