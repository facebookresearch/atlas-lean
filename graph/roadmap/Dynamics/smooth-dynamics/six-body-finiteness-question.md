# The planar six-body finiteness question

Fix six positive real masses $m_1,\ldots,m_6$. Are there only finitely many similarity classes of planar Newtonian central configurations for **every** such choice of masses?

Here the six positions $q_i\in\mathbb R^2$ are distinct and labeled. With $c=(\sum_i m_i q_i)/(\sum_i m_i)$ their center of mass, the central configuration condition asks for one real $\lambda>0$ such that

$$
\lambda(q_i-c)=\sum_{j\ne i}\frac{m_j}{\lVert q_i-q_j\rVert^3}(q_i-q_j)\qquad (1\le i\le 6).
$$

Compare tuples under a common translation, rotation and positive change of scale, keeping the labels fixed. This is a question, not a finiteness assertion or a claim about its current status.

## Depends on

- [Euclidean plane](entropy-dimension-and-lyapunov-exponents/euc-plane.md)
- [Configurations without collisions](../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/without-collisions.md)
- [Mutual distances](../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/r.md)
- [Sum over a finite set](../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

## Expansion

Relate similarity classes to the [normalized equations](normalized-planar-central-configuration.md), accounting for the remaining choices of orientation of the horizontal line. In that system the [center of mass is zero](zero-center-of-mass-for-normalized-central-configurations.md). A positive answer must cover all positive mass tuples, not only generic ones. A negative answer requires one fixed positive tuple with infinitely many classes.

## Background

- [Hyperbolic motions in the N-body problem](../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/README.md): the Newtonian equations of motion.

## Sources

- Alain Albouy and Vadim Kaloshin, *Finiteness of central configurations of five bodies in the plane*, Annals of Mathematics 176 (2012), 535–588, [§1, pp. 535–536 and the discussion of Smale’s sixth question on p. 538](https://annals.math.princeton.edu/wp-content/uploads/annals-v176-n1-p10-p.pdf#page=1).
- Ke-Ming Chang and Kuo-Chang Chen, *Toward finiteness of central configurations for the planar six-body problem by symbolic computations*, preprint (2023), [arXiv:2303.02853v1, §1, (1.2) and the finiteness conjecture, pp. 2–3; §2.1, (2.1), p. 5](https://arxiv.org/pdf/2303.02853v1#page=2).
- Zhe Chen and Zhicheng Tong, *Finiteness of planar central configurations of six bodies for all positive masses: Part I, exceptional-mass first limits*, preprint (2026), [arXiv:2610.23329v1, abstract](https://arxiv.org/abs/2610.23329v1).
