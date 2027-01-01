# Separated inputs with nearby measurements

Let $X$ and $Y$ be metric spaces with distances $d_X$ and $d_Y$. Fix $\varepsilon,\eta>0$ and a finite set $P\subseteq X$ such that $d_X(x,x')\ge\varepsilon$ for all distinct $x,x'\in P$. Let $F:P\to Y$ give the measurement at each input.

Suppose a finite set $N\subseteq Y$ satisfies

$$
|N|<|P|,\qquad
\forall x\in P\quad \exists y\in N\quad d_Y(F(x),y)\le\eta.
$$

Then there are distinct $x_1,x_2\in P$ with

$$
d_X(x_1,x_2)\ge\varepsilon,\qquad d_Y(F(x_1),F(x_2))\le 2\eta.
$$

## Depends on

- [Non-strictly separated sets](../../../../../Topology/general-topology/is-separated.md)

## Proof depends on

- [Non-strictly separated sets](../../../../../Topology/general-topology/is-separated.md)
- [Counting through a map that is injective on a finite set](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-le-card-of-inj-on.md)

## Sources

- H. Koch, A. Rüland and M. Salo, [*On instability mechanisms for inverse problems*](https://arxiv.org/pdf/2012.01855v3#page=18), Ars Inveniendi Analytica (2021), Paper No. 7, §3.1, pp. 18–19: Definition 3.1 and the finite pigeonhole step at (3.3) in the proof of Theorem 3.3.
