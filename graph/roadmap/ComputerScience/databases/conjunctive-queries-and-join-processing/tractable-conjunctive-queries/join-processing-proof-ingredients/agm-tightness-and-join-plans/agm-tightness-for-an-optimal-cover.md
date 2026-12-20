# Tightness of the AGM bound for an optimal fractional edge cover

Let $Q$ be a full natural join with at least one attribute, each attribute having a countably
infinite domain. Write $\sigma$ for the set of relation names in $Q$. For an instance $D$, let
$R(D)$ be the finite set of tuples for $R \in \sigma$, let $|D| = \sum_{R \in \sigma}|R(D)|$,
and write $Q(D)$ for the full join of these relations.

For every minimum-weight fractional edge cover $(x_R)_{R \in \sigma}$ of $Q$ and every natural
number $N_0$, there is an instance $D$ with $|D| \ge N_0$ such that

$$
|Q(D)| \ge \prod_{R \in \sigma} |R(D)|^{x_R}
$$

and there is a natural number $L$ such that $|R(D)| \le L$ for every $R \in \sigma$, with
$|R(D)| = L$ whenever $x_R > 0$. A factor with exponent zero is taken to be $1$.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](../../../join-processing/natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Full natural join](../../../join-processing/full-join.md)

## Proof depends on

- [Fractional edge cover number equals fractional independence number](../fractional-edge-cover-number-equals-fractional-independence-number.md)
- [Strong linear programming duality](../../../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)
- [Exists rat nonneg mul Vec le](../../../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/rational-witnesses-for-linear-programs/exists-rat-nonneg-mul-vec-le.md)
- [Objectives eq iff complementary Slackness](../../../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/complementary-slackness-for-the-inequality-form/objectives-eq-iff-complementary-slacknes.md)

## Sources

- A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42(4) (2013), author version [arXiv:1711.03860v1](https://arxiv.org/abs/1711.03860v1), §2, p. 5; §3.1, Lemma 4 and its proof, pp. 7–8.
