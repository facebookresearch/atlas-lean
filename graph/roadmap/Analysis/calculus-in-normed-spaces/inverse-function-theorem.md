# Inverse function theorem

Let $d\ge1$ and $k\ge1$, let $U\subseteq\mathbb R^d$ be open, and let $f:U\to\mathbb R^d$ be of class $C^k$. If $a\in U$ and the derivative $Df(a)$ is an invertible linear map, then there are open sets $V\subseteq U$ with $a\in V$ and $W\subseteq\mathbb R^d$ with $f(a)\in W$ such that $f$ restricts to a bijection $V\to W$ whose inverse $g:W\to V$ is of class $C^k$, with

$$Dg(f(x))=Df(x)^{-1}\qquad\text{for every }x\in V.$$

## Expansion

The proof has three parts: construct one inverse on an open image, differentiate that inverse at an arbitrary image point, and recover its full order of regularity without shrinking the image again.

**One estimate gives injectivity.** Write $A=Df(a)$ and $q=1/2$. By continuity of $Df$, choose a ball $V$ about $a$ inside $U$ on which $\|I-A^{-1}Df(x)\|\le q$. If $Df(x)v=0$, then $v=(I-A^{-1}Df(x))v$, so $\|v\|\le q\|v\|$ forces $v=0$. By rank–nullity its image has dimension $d$; thus $Df(x)$ is invertible throughout $V$. For each target $y$ set $T_y(x)=x+A^{-1}(y-f(x))$. Its derivative is $I-A^{-1}Df(x)$, independent of $y$. On the segment from $x$ to $z$ in $V$, project $T_y$ onto the unit direction of $T_y(z)-T_y(x)$ (unless the difference is zero). The scalar mean value theorem and Cauchy–Schwarz bound the projected increment, and hence the norm of the increment, by $q\|z-x\|$. Rearranging gives

$$(1-q)\|z-x\|\le \|A^{-1}(f(z)-f(x))\|\le \|A^{-1}\|\,\|f(z)-f(x)\|.$$

Thus $f$ is injective on $V$ and its inverse $g$ on $W=f(V)$ is Lipschitz. This estimate alone does not prove that $W$ is open.

**Existence near each image point gives openness.** Given $y_0=f(x_0)$ in $W$, choose $r>0$ with the closed ball $C=\overline B(x_0,r)$ inside $V$. If $\|A^{-1}\|\,\|y-y_0\|<(1-q)r$, then for every $z\in C$,

$$\|T_y(z)-x_0\|\le q\|z-x_0\|+\|A^{-1}(y-y_0)\|<r.$$

Now $T_y$ maps $C$ into itself. The ball contains $x_0$ and is complete: a Cauchy sequence in it converges in the finite-dimensional real space $\mathbb R^d$, and its limit lies in $C$ since the ball is closed. Its $n$th iterate is $q^n$-Lipschitz by induction, and $q^n\to0$, so it has a fixed point there. Existence is the fixed-point theorem's contribution; uniqueness already follows because two fixed points would have distance at most $q$ times their distance. A fixed point solves $f(z)=y$. This puts a neighbourhood of each $y_0$, not just of $f(a)$, inside $W$. Both ball conditions matter: $t\mapsto 1+t/2$ contracts distances on $[-1,1]$ but does not preserve it; $t\mapsto(1+t)/2$ preserves $(0,1)$ but has no fixed point there.

**Differentiate the same inverse.** Fix any $y=f(x)$ in $W$. For small $v$, put $h=g(y+v)-x$. The lower bound above gives $\|h\|\le \|A^{-1}\|\,\|v\|/(1-q)$. Differentiating **$f$** at $x$ yields $v=Df(x)h+o(\|h\|)$, whence $h=Df(x)^{-1}v+o(\|v\|)$. This proves differentiability of $g$ rather than assuming it in the chain rule. The inverse derivative generally varies: for $f(t)=t+t^2$ on $(-1/4,1/4)$ it is $1/(1+2t)$ at $f(t)$, although it is $1$ at $f(0)$.

**Recover $C^k$.** Inversion on invertible matrices is smooth (the adjugate has polynomial entries and the determinant in the denominator is nonzero). Since $g$ and $Df$ are continuous, $Dg=\mathrm{inv}\circ Df\circ g$ is continuous on $W$. If $1\le j<k$ and $g$ is $C^j$ there, then $Df$ is at least $C^j$ on $V$, so the same composition makes $Dg$ of class $C^j$ on $W$. The open-set derivative criterion gives $g\in C^{j+1}(W)$. The starting case and every induction step use the original $V,W,g$.

## Depends on

- [Open sets of a topology](../../Topology/topological-spaces/topological-space.md)
- [Bijective functions](../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Linear maps](../../Algebra/modules/linear-map.md)
- [Linear equivalences](../../Algebra/modules/semilinear-equivalences/statement.md)
- [Continuous linear maps](../../Topology/topological-modules/continuous-linear-maps/continuous-semilinear-maps.md)
- [Continuous linear equivalences](../../Topology/topological-modules/continuous-linear-equivalences/bicontinuous-semilinear-equivalences.md)
- [Fréchet derivative at a point](frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Completeness of finite-dimensional subspaces](../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [Linear equivalences in finite dimension](local-inversion/linear-equivalences-in-finite-dimension.md)
- [Openness of the set of linear isomorphisms](local-inversion/openness-of-linear-isomorphisms.md)
- [Continuity of the derivative on an open set](local-inversion/continuity-of-the-derivative.md)
- [The open partial homeomorphism of a differentiable map](local-inversion/open-partial-homeomorphism.md)
- [The base point belongs to the source](local-inversion/base-point-in-source.md)
- [Open images inside the source](local-inversion/open-images.md)
- [Derivative of the inverse on the target](local-inversion/derivative-of-the-inverse.md)
- [Higher regularity of the inverse on the target](local-inversion/regularity-of-the-inverse.md)

## Informally uses

- [Rank–nullity in finite dimension](../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Scalar mean value theorem](../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Cauchy–Schwarz inequality](../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Existence of a fixed point from Lipschitz bounds on iterates](../fixed-point-theory/exists-fixed-point-of-iterate-lipschitz.md)
- [Regularity of operator inversion at an isomorphism](smooth-maps/regularity-of-operator-inversion.md)
- [Composition of continuously differentiable maps on sets](smooth-maps/composition-on-sets.md)
- [The derivative criterion for one more order on an open set](smooth-maps/derivative-criterion-on-an-open-set.md)

## Sources

- Jiří Lebl, [*Basic Analysis II*, v6.3, Theorem 8.5.1, pp. 51–54](https://www.jirka.org/ra/realanal2.pdf#page=51): the $C^1$ inverse on an open image and its derivative there. See also Proposition 8.2.6 on invertible operators and Proposition 8.4.2 on the convex-set estimate.
- Reyer Sjamaar, [*Manifolds and Differential Forms*, revised edition (2017), Appendix B, p. 150](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=156): Theorem B.6 preserves the order in implicit solution; specializing its equation to $f(x)-y=0$ gives the inverse case. B.7 is stated for $C^1$ maps. The proof above obtains the higher orders directly.
- W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw-Hill, 1976, Chapter 9.
- M. Spivak, *Calculus on Manifolds*, W. A. Benjamin, 1965, Chapter 2.
