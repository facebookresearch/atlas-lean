# Detecting point sections by finite étale covers

Let $U$ be a smooth geometrically connected affine curve over a finite field $k$. Fix a geometric
base point, put $\Pi=\pi_1^{\mathrm{\acute et}}(U)$ and let $p:\Pi\to G_k$ be the projection
to the absolute Galois group. Let $s:G_k\to\Pi$ be a continuous section of $p$. For an open
subgroup $H\subseteq\Pi$, let $U_H\to U$ be the connected finite étale cover with geometric
fibre the left coset set $\Pi/H$.

The section $s$ is induced by some $x\in U(k)$, up to conjugation by $\ker p$, if and only if

$$
U_H(k)\ne\varnothing\quad\text{for every open }H\subseteq\Pi\text{ containing }s(G_k).
$$

The test asks only for existence at each level, not for a specified compatible family of points.

## Depends on

- [Section map from rational points](section-map-from-rational-points.md)
- [Classification of finite étale covers](../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md)

## Proof depends on

- [The homotopy exact sequence](homotopy-exact-sequence-for-etale-fundamental-group.md)
- [The fibre functor equivalence with continuous actions](../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/galois-category-of-finite-etale-coverings/galois-category-equivalence.md)

## Sources

- Hiroaki Nakamura, Akio Tamagawa and Shinichi Mochizuki,
  [*The Grothendieck Conjecture on the Fundamental Groups of Algebraic Curves*](https://www.kurims.kyoto-u.ac.jp/~motizuki/The%20Grothendieck%20Conjecture%20on%20the%20Fundamental%20Groups%20of%20Algebraic%20Curves.pdf),
  Sugaku 50 (1998), authors’ English text, §1.1, p. 2, §1.2, p. 4, and §3.1, condition $(*)$
  and its proof, pp. 9–10.
- For the inverse limit step in that proof: Mathlib,
  [`nonempty_sections_of_finite_inverse_system`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/CofilteredSystem.lean#L110 "nonempty_sections_of_finite_inverse_system").
