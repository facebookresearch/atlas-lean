# Generic small tilts separate the zeros of a Weierstrass polynomial

Let $D'\times D_n\subset\mathbb C^{n-1}\times\mathbb C$ be a polydisc containing the origin. Let $P(x,t)$ be monic of degree $k$ in $t$, with holomorphic lower coefficients on $D'$ vanishing at $x=0$. Suppose that outside the zero set of a nonzero holomorphic discriminant in $D'$, the polynomial $t\mapsto P(x,t)$ has $k$ simple zeros. There is a ball $B$ about $0$ in $\mathbb C^{n-1}$ and a dense open subset $W\subset B$ such that for each $e\in W$ the holomorphic function

$$t\longmapsto P((1-t)e,t)$$

has exactly $k$ distinct zeros in $D_n$. These slices come from lines through $(0,1)$, not from parallel translations of the original vertical line. The tilted function need not be a polynomial in $t$.

## Depends on

- [Is Weierstrass Polynomial](is-weierstrass-polynomial.md): the central polynomial is $P(0,t)=t^k$; vanishing of the lower coefficients is at the parameter origin.
- [Multiplicity of a root of $f = w$](../../entire-functions/tur-n-s-three-value-problem/root-mult.md): a simple zero has multiplicity one. The conclusion counts distinct points in the last coordinate disc.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the polydisc is a product of open coordinate discs of finite radii, and the tilt parameters range over a Euclidean ball.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy is complex differentiability on the indicated open set.

## Proof depends on

- [Weierstrass preparation theorem](../weierstrass-preparation.md): write $H(e,t)=P((1-t)e,t)$. Near $(0,0)$ preparation gives $H$ as a nonvanishing factor times a monic degree-$k$ polynomial $Q(e,t)$ with holomorphic coefficients. Choose $0<\rho<1$ with $\{|t|\le\rho\}\subset D_n$ inside this preparation neighborhood for all sufficiently small $e$.
- [Rouché's theorem on a disc](../../cauchy-theory/rouch-s-theorem/rouche-closed-ball.md): $D_n$ is bounded, so $(1-t)e$ lies uniformly near zero for all $t\in D_n$ as $e\to0$. The lower coefficients of $P$ then give $|H(e,t)-t^k|<\rho^k$ uniformly on $D_n$ for small $e$ and $k>0$. No zero occurs at $|t|\ge\rho$; comparison on the circle counts exactly $k$ inside, with multiplicity. These are precisely the roots of $Q$. If $k=0$ there are none.
- [Symmetric polynomials in the roots are polynomials in the coefficients](../../../../Algebra/polynomials/symmetric-polynomial-in-esymm.md): the product of squared differences of unordered pairs of roots of $Q$ is a symmetric polynomial in its roots, hence a holomorphic function of $e$. Its nonzero set consists of the parameters giving $k$ distinct roots. It remains to show this function is not identically zero.
- [Local normal form, nonconstant case](../../cauchy-theory/local-normal-form-of-holomorphic-functions/exists-eq-add-pow.md): choose a direction $v$ such that the original discriminant on $x=sv$ is not identically zero (take the line to a point where it is nonzero). A holomorphic function of one variable not identically zero has isolated zeros, so $A(s,t)=P(sv,t)$ has only simple roots when $0<|s|$ is sufficiently small. For $n=1$ there is no tilt and the conclusion is already the hypothesis.
- [Rouché's theorem for bounded open sets](../../cauchy-theory/rouch-s-theorem/rouche-of-is-bounded.md): let $e=bv$ and put $G(b,t)=A((1-t)b,t)$. Among sufficiently small nonzero $b$ choose $b_0$ giving the largest distinct-root count. Enclose its distinct roots in disjoint small discs inside $|t|<\rho$. Each disc retains its multiplicity by the strict boundary comparison with $G(b_0,\cdot)$ for $b$ near $b_0$. Maximality forces just one distinct root per disc. If its multiplicity is $m$, local preparation at the root gives a monic factor of degree $m$ in the translated coordinate; minus its next coefficient divided by $m$ is the translated root. Hence that root is a holomorphic function $h(b)$.
- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): if $m>1$, then $G_t(b,h(b))=0$. Differentiating $G(b,h(b))=0$ gives $G_b(b,h(b))=0$. By the chain rule, with $s=(1-h(b))b$, these two equalities give $A_t-bA_s=0$ and $(1-h(b))A_s=0$ at $(s,h(b))$. Since $|h(b)|<\rho<1$ and $b\ne0$, this implies $A_t=0$ at a root with small nonzero $s$, contradicting simplicity. Thus every root for $b_0$ is simple.
- [The complement of the zero set is dense](../zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md): the tilted discriminant, now known to be nonzero somewhere, has dense nonzero set on the small parameter ball. That set is open by continuity.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=192), v4.5 (December 9, 2026), §6.6. The generic tilt is used in the proof of Theorem 6.6.5, p. 191; its normalized line family and the dense-open assertion are posed as an exercise in Exercise 6.6.7(a)–(b), p. 192. See §6.2, Theorem 6.2.3, p. 170, for preparation and §6.3, Proposition 6.3.2, p. 177, for holomorphic root labels when the distinct count is constant.
