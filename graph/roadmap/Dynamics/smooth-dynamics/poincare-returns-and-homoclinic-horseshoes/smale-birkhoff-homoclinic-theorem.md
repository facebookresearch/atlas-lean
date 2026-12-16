# Smale–Birkhoff homoclinic theorem

A transversal homoclinic point of a hyperbolic fixed point forces horseshoe dynamics: some iterate of the diffeomorphism has a hyperbolic invariant set on which it is conjugate to the full shift on two symbols.

Let $f:\mathbb R^n\to\mathbb R^n$ be a $C^1$ diffeomorphism and let $p$ be a hyperbolic fixed point of $f$: $f(p)=p$ and no eigenvalue of $Df(p)$ has modulus $1$. Its stable and unstable sets are

$$
W^s(p)=\{x:\ f^k(x)\to p\text{ as }k\to\infty\},\qquad W^u(p)=\{x:\ f^{-k}(x)\to p\text{ as }k\to\infty\}.
$$

A homoclinic point of $p$ is a point $q\ne p$ in $W^s(p)\cap W^u(p)$. It is transversal if $W^s(p)$ and $W^u(p)$ intersect transversally at $q$: near $q$ they contain embedded $C^1$ submanifolds through $q$, of the dimensions of the stable and unstable subspaces of $Df(p)$, whose tangent spaces at $q$ together span $\mathbb R^n$.

Equip $\Sigma_2=\{0,1\}^{\mathbb Z}$ with the product topology and the left shift $(\sigma s)_i=s_{i+1}$. If $p$ has a transversal homoclinic point $q$, then there are an integer $m\ge1$, a set $\Lambda\subseteq\mathbb R^n$ with $f^m(\Lambda)=\Lambda$ that is a hyperbolic invariant set for $f^m$, and a homeomorphism $h:\Lambda\to\Sigma_2$ with

$$
h\circ f^m=\sigma\circ h\quad\text{on }\Lambda .
$$

## Depends on

- [Hyperbolic linear map](../stable-manifold-theorem/is-hyperbolic-linear.md)
- [Hyperbolic invariant set](../shadowing-lemma/is-hyperbolic.md)
- [Full shift space](../../topological-symbolic-dynamics/full-shift-and-cellular-automata/full-shift-space.md)
- [Unit shift](../../topological-symbolic-dynamics/full-shift-and-cellular-automata/unit-shift.md)

## Proof depends on

None.

## Expansion

Teschl states the theorem and sketches only the idea of its proof, pointing to C. Robinson's book for the details; a full expansion needs a settled source for each of the following nonlinear steps.

1. $C^1$ stable and unstable manifolds: near $p$, the local stable and unstable sets of $f$ are $C^1$ embedded discs tangent at $p$ to the stable and unstable subspaces of $Df(p)$ (Teschl, Theorems 10.5 and 10.6, stated there with the proof left to the reader), and $W^s(p)$, $W^u(p)$ are the unions of their images under the iterates $f^{-k}$, respectively $f^k$. The graph's [local stable and unstable sets at a hyperbolic fixed point](../stable-manifold-theorem/stable-unstable-manifolds-exist.md) give only the set-level part, with no $C^1$ structure or tangency, which the transversality hypothesis needs.
2. Invariance of transversal homoclinic points: every point $f^k(q)$, $k\in\mathbb Z$, is again a transversal homoclinic point, and $f^k(q)\to p$ as $k\to\pm\infty$ (Teschl, p. 333).
3. The horseshoe step: for an open set containing an arc of $W^u(p)$ between two successive homoclinic points, a suitable iterate $f^m$ maps it across itself in the pattern of a horseshoe lying along $W^s(p)$ (Teschl's sketch, p. 334). Making this precise needs the behaviour of iterated discs transverse to $W^s(p)$ near $p$ (an inclination lemma) and nonlinear estimates for the images of strips; neither is in Teschl.
4. The invariant set of $f^m$ in that set: its hyperbolicity, and the conjugacy of $f^m$ on it to $(\Sigma_2,\sigma)$ through itineraries.

## Related topics

- [Topological conjugacy of the Smale horseshoe to the two-shift](../bifurcations-and-chaotic-attractors/smale-horseshoe-symbolic-conjugacy.md): the affine model of the horseshoe in step 3, whose conjugacy argument the nonlinear step must replace with estimates.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=344), AMS Graduate Studies in Mathematics 140, author's preliminary version, §13.2, pp. 333–334: homoclinic and transversal homoclinic points and Theorem 13.2 (Smale–Birkhoff) with the idea of its proof; the bibliographical notes to Chapter 13, p. 341, point to C. Robinson's book for a complete proof. Topological equivalence of discrete dynamical systems, §11.3, p. 296; the two-sided shift space, §11.5, p. 306, (11.34)–(11.35); the local stable and unstable manifolds of maps, §10.4, pp. 287–288, Theorems 10.5 and 10.6.
