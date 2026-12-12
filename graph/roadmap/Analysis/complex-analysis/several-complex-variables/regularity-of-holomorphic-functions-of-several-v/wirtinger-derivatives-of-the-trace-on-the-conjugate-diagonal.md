# Wirtinger derivatives of the trace on the conjugate diagonal

Let $V\subseteq\mathbb C^n\times\mathbb C^n$ be a domain meeting the set $\{(z,\bar z):z\in\mathbb C^n\}$. Write $(Z,\zeta)$ for its two independent complex coordinates. For holomorphic $F:V\to\mathbb C$, define $h(z)=F(z,\bar z)$ on the open set $U=\{z:(z,\bar z)\in V\}$, where conjugation is coordinatewise.

For any multi-indices $\alpha,\beta\in\mathbb N_0^n$ and every $z\in U$,

$$\partial_z^\alpha\partial_{\bar z}^\beta h(z)=(\partial_Z^\alpha\partial_\zeta^\beta F)(z,\bar z).$$

Each multi-index entry gives the number of derivatives in its coordinate. On the left the operators are the Wirtinger derivatives: for $z_j=x_j+iy_j$, they are $(\partial_{x_j}-i\partial_{y_j})/2$ and $(\partial_{x_j}+i\partial_{y_j})/2$, respectively. On the right one differentiates holomorphically in the independent variables **before** restricting to the diagonal.

## Depends on

- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): in the coordinate direction this is the barred Wirtinger operator; the unbarred one has the opposite sign on the imaginary-direction term.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy of $F$ on $V$ means complex Fréchet differentiability in the independent variables $(Z,\zeta)$ jointly at every point; the trace $h$ need not be holomorphic.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): the trace domain is open as the preimage of $V$ under the continuous map $z\mapsto(z,\bar z)$.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the real chain rule to the trace. If $A=\partial_{Z_j}F$ and $B=\partial_{\zeta_j}F$ at $(z,\bar z)$, complex linearity of the ambient derivative gives $h_{x_j}=A+B$ and $h_{y_j}=iA-iB$. The Wirtinger half-difference and half-sum therefore give $A$ and $B$ respectively.
- [Holomorphic functions of several variables are smooth](cont-diff-on-infty-of-differentiable-on.md): the ambient function is smooth over $\mathbb C$ on $V$, so its coordinate derivatives of every order are again holomorphic there. Apply the first-order identities successively to those derivatives.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=106), v4.5 (December 9, 2026), §3.1, first-order identities and mixed-derivative induction in the proof of Lemma 3.1.4, printed pp. 106–107; the barred-derivative formula for a complexification is restated immediately after Proposition 3.1.5, p. 108.
