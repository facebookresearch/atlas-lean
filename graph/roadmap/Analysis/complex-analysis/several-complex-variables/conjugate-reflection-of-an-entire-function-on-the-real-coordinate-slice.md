# Conjugate reflection of an entire function on the real coordinate slice

Let $f:\mathbb C^n\to\mathbb C$ be entire, and write $\bar z$ for componentwise conjugation. The function $f^\sharp(z)=\overline{f(\bar z)}$ is entire. Moreover,

$$f(\mathbb R^n)\subseteq\mathbb R\quad\Longleftrightarrow\quad f^\sharp(z)=f(z)\text{ for every }z\in\mathbb C^n.$$

Both conjugations matter: $f^\sharp$ is not the pointwise complex conjugate of $f$.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): entire means complex differentiable at every point of $\mathbb C^n$.
- [Real axis](../cauchy-theory/removable-lines-for-holomorphic-functions/real-axis.md): the real coordinate slice consists of the points all of whose coordinates lie on the real axis. These are precisely the fixed points of componentwise conjugation.

## Proof depends on

- [Linear map](../../../Algebra/modules/linear-map.md): let $A$ be the complex derivative of $f$ at $\bar z$. The map $h\mapsto\overline{A(\bar h)}$ is additive and complex-linear: the scalar is conjugated once on input and once on output. In the first-order expansion for $f(\bar z+\bar h)$, conjugating the remainder preserves its norm, and $\|\bar h\|=\|h\|$. This gives the complex derivative of $f^\sharp$ at $z$.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): if $f$ is real on $\mathbb R^n$, then $f=f^\sharp$ there. Given $z=x+iy$ with $x,y\in\mathbb R^n$, restrict the two entire functions to $t\mapsto x+ty$ for $t\in\mathbb C$. Their restrictions are entire and agree for all real $t$, hence also at $t=i$, which gives agreement at $z$. Conversely, at each real point $x$ the equality $f(x)=f^\sharp(x)$ says $f(x)=\overline{f(x)}$.

## Related topics

- [Schwarz reflection principle](../cauchy-theory/schwarz-reflection.md): the plane principle starts with data on one side of the real axis and constructs an extension. Here $f$ is already entire; the real trace characterizes its symmetry.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=30), v4.5 (December 9, 2026), §1.3. The two assertions are posed as an exercise in Exercise 1.3.2, printed p. 30. The notation here distinguishes reflection of both argument and value from conjugation of the value alone. See also Lemma 3.1.2, p. 104, for uniqueness from a real coordinate slice.
- Pinned Mathlib, [differentiating a function conjugated on both sides](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Star.lean#L117-L130): the pointwise derivative rule applies to the first assertion, not to the characterization by real values.
