# Descent of blow-up sequence functors along smooth surjections

Let $k$ be a field and $B$ a [blow-up sequence functor](../simple-normal-crossing-divisor.md) whose
domain is the class of affine schemes of finite type over $k$, disconnected ones included, and which
commutes with smooth surjections. Then exactly one blow-up sequence functor $\bar B$ on the class of
all schemes $X$ of finite type over $k$ restricts to $B$ on affine schemes and commutes with smooth
surjections.

Cover $X$ by **finitely many** affine opens $U_i$ (a scheme of finite type is quasi-compact),
apply $B$ to the affine scheme $X' = \coprod_i U_i$, which maps to $X$ by a smooth surjection, and
descend $B(X')$ to $X$ by comparing its two pull-backs to $X' \times_X X' = \coprod_{i, j} U_i \cap
U_j$; this is why the functor must be defined on disconnected affine schemes (Warning 38). The two
projections $X' \times_X X' \to X'$ are surjective étale morphisms, not open immersions. When $X$ is
not separated the overlaps $U_i \cap U_j$ need not be affine (glue two affine planes along the
punctured plane: the overlap is $\mathbb{A}^2 \setminus \{0\}$), so $B$ cannot be evaluated on them
directly: cover $X' \times_X X'$ by a finite disjoint union $V$ of affine opens; both composites $V
\to X'$ are smooth surjections, so the two pull-backs of $B(X')$ to $V$ are both $B(V)$, their
centres agree on $X' \times_X X'$, and the centres descend to $X$ stage by stage, since blowing up
commutes with flat base change.

Kollár's proof applies $B$ to the disjoint union of the overlaps $U_i \cap U_j$ itself, which is an
affine scheme when $X$ is separated.

## Depends on

- [Simple normal crossing divisor](../simple-normal-crossing-divisor.md), for blow-up sequences and blow-up
  sequence functors
- [Smooth morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md),
  for smooth surjections

## Proof depends on

- [Blow-ups along smooth centres and total transforms](blow-ups-along-smooth-centres.md), for the
  compatibility of blowing up with flat base change (item 4), which holds for arbitrary schemes,
  applied along the smooth surjections $X' \to X$ and $V \to X'$

## Sources

- J. Kollár, "Resolution of singularities – Seattle lecture", arXiv:math/0508332 (version 3),
  <https://arxiv.org/abs/math/0508332v3>: Proposition 37 with its proof and Warning 38, p. 26.
