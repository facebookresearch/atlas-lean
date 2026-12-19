# Extension from one affine line despite nonzero Dolbeault cohomology

There is a domain $U\subset\mathbb C^2$ and a complex affine line $L$ for which $H^{0,1}_{\bar\partial}(U)\ne0$ but every holomorphic function on $U\cap L$ is the restriction of a holomorphic function on $U$. The extension property is required only for the one line $L$.

## Depends on

- [Dolbeault complex and cohomology](../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md): in bidegree $(0,1)$ the quotient is the smooth $\bar\partial$-closed forms modulo the barred differentials of smooth functions on $U$.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): a domain is a connected open subset of $\mathbb C^2$.
- [Linear map](../../../../Algebra/modules/linear-map.md): a complex affine line in $\mathbb C^2$ is a level set of a nonzero complex-linear functional, and an affine parametrization gives its complex coordinate.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy is complex differentiability on the indicated open set, using the line coordinate on the slice.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): take $U=\mathbb C^2\setminus\{(0,0)\}$ and $L=\{(z,1):z\in\mathbb C\}$. $L$ misses the deleted point, so a function on $U\cap L$ has the form $(z,1)\mapsto h(z)$ for an entire $h$. The projection gives the extension $F(z,w)=h(z)$ even on all of $\mathbb C^2$: its real derivative is a composition of complex-linear maps.
- [Bar Deriv Along eq zero of differentiable At](../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-eq-zero-of-differentiabl.md): for the cohomology assertion put $r=|z|^2+|w|^2$, $A=\bar w/(zr)$ on $z\ne0$ and $B=-\bar z/(wr)$ on $w\ne0$. Their difference on the overlap is the holomorphic function $1/(zw)$, so $\bar\partial A$ and $\bar\partial B$ define a single smooth form $\eta$. It is closed since locally it is a barred differential and $\bar\partial^2=0$.
- [Leibniz rule for Wirtinger derivatives](../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md): if $\eta=\bar\partial v$ for a smooth $v$ on $U$, let $G=zv-\bar w/r$. On $z\ne0$ it is $z(v-A)$, and on $w\ne0$ it is $z(v-B)-1/w$. Both expressions have zero barred differential by the product rule.
- [Bar Deriv Along](../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): for every direction $e$, vanishing of the barred differential gives $DG(e)+iDG(ie)=0$. The real derivative of $G$ is thus complex-linear and its real differentiability remainder is unchanged, so $G$ is holomorphic on $U$.
- [Hartogs extension theorem](../../several-complex-variables/hartogs-extension-theorem/hartogs-extension.md): the punctured space is connected and the missing singleton is compact, so $G$ extends holomorphically to $\mathbb C^2$. Yet $G(0,w)=-1/w$ for $w\ne0$, which precludes continuity at the origin. Thus $\eta$ has nonzero cohomology class.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=147), v4.5 (December 9, 2026), §4.5. The counterexample is posed as an exercise in Exercise 4.5.2, printed p. 147. The witness line $w=1$ used in the proof is our choice. The nonzero class on the punctured space and the auxiliary function used to prove nonexactness are from Example 4.4.3, p. 140. Example 4.5.1, p. 146, concerns a different line, $w=0$, for which extension fails.
