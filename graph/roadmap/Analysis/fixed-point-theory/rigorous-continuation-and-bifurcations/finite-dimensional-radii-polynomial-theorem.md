# Finite-dimensional radii-polynomial existence and uniqueness theorem

On $\mathbb{R}^m$ with the maximum norm, componentwise bounds $Y$ on the defect and $Z(r)$ on the derivative of a $C^1$ map $T$ over a ball of radius $r$ give a contraction as soon as every radii polynomial $Y_k + Z_k(r) - r$ is negative; applied to a Newton-like map $T(x) = x - AF(x)$ this encloses a unique zero of $F$. This is the finite-dimensional counterpart of the [radii polynomial fixed-point enclosure theorem](../radii-polynomial-and-pde-cap/radii-polynomial-fixed-point-enclosure-theorem.md) on weighted sequence spaces; here no polynomial structure of $Z$ and no sequence space is involved.

**Setting.** Let $m \ge 1$, equip $\mathbb{R}^m$ with $\|x\|_\infty = \max_{1 \le k \le m} |x_k|$, and write $B_r(x) = \{y \in \mathbb{R}^m : \|y - x\|_\infty \le r\}$ for the closed ball. Let $U \subseteq \mathbb{R}^m$ be open, $T = (T_1, \dots, T_m) \in C^1(U, \mathbb{R}^m)$, $\bar{x} \in U$, and let $r > 0$ with $B_r(\bar{x}) \subseteq U$. Suppose $Y = (Y_1, \dots, Y_m) \in \mathbb{R}^m$ and $Z(r) = (Z_1(r), \dots, Z_m(r)) \in \mathbb{R}^m$ satisfy, for every $k = 1, \dots, m$,

$$
|T_k(\bar{x}) - \bar{x}_k| \le Y_k \qquad \text{and} \qquad \sup_{b, c \in B_r(0)} |DT_k(\bar{x} + b)\, c| \le Z_k(r).
$$

**(a) Contraction criterion (Lessard, Theorem 2).** If $\|Y + Z(r)\|_\infty < r$, then $T$ maps $B_r(\bar{x})$ into itself and is a contraction there with constant $\kappa = \|Z(r)\|_\infty / r < 1$; in particular $T$ has exactly one fixed point in $B_r(\bar{x})$.

**(b) Radii polynomials (Lessard, Definition 3).** The radii polynomials associated with these bounds are

$$
p_k(r) := Y_k + Z_k(r) - r, \qquad k = 1, \dots, m.
$$

**(c) Enclosure of a zero (Lessard, Corollary 3).** Let $F \in C^1(U, \mathbb{R}^m)$, let $A : \mathbb{R}^m \to \mathbb{R}^m$ be an invertible linear map, and let $T(x) := x - A F(x)$, with $Y$ and $Z(r)$ as above for this $T$. If $p_k(r) < 0$ for every $k = 1, \dots, m$, then $F$ has exactly one zero in $B_r(\bar{x})$.

In applications $\bar{x}$ is a numerical approximation of a zero, $A$ is an approximate inverse of $DF(\bar{x})$, and the inequalities $p_k(r) < 0$ are checked with interval arithmetic.

## Depends on

None.

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- J.-P. Lessard, *Rigorous verification of saddle-node bifurcations in ODEs*, Indag. Math. (N.S.) 27(4) (2016), 1013–1026, Section 3, (3.1)–(3.3), Theorem 2, Definition 3 and Corollary 3, [DOI:10.1016/j.indag.2016.06.012](https://doi.org/10.1016/j.indag.2016.06.012). Numbering follows the author's version of the article.
