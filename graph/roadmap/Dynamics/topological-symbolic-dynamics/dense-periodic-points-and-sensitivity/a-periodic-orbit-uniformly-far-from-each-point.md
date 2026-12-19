# A periodic orbit uniformly far from each point

Let $f:X\to X$ be a chaotic continuous map in the sense of Devaney on an infinite metric space $(X,d)$. There exists $c>0$ such that for every $x\in X$ there is a periodic point $q$ whose entire forward orbit stays at distance at least $c$ from $x$:

$$
d(x,f^j(q))\ge c\qquad\text{for every integer }j\ge0.
$$

The point $q$ may depend on $x$; the separation $c$ does not.

## Depends on

- [Devaney chaos on an infinite metric space](devaney-chaos-on-an-infinite-metric-space.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Preperiodic point of a given type](../preperiodic-points-and-grand-orbits/is-preperiodic-pt-of-type.md) (type $(0,m)$ for a positive period $m$)
- [Forward orbit](../preperiodic-points-and-grand-orbits/forward-orbit.md)
- [The distance to a set is 1-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md)

## Proof depends on

- [A set is dense iff it meets every nonempty basis element](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md)
- [Preperiodic point of a given type](../preperiodic-points-and-grand-orbits/is-preperiodic-pt-of-type.md) (type $(0,m)$ for a positive period $m$)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)

## Expansion

- Prove that there exist [periodic points](../preperiodic-points-and-grand-orbits/is-preperiodic-pt-of-type.md) $q_1,q_2\in X$ with disjoint finite [forward orbits](../preperiodic-points-and-grand-orbits/forward-orbit.md) (used without proof in Teschl, 2012, Section 11.3, p. 297, proof of Lemma 11.3).
- Prove that for any two disjoint nonempty finite subsets $A,B\subseteq X$, $\min\{d(a,b):a\in A,\ b\in B\}>0$ (used without proof in Teschl, 2012, Section 11.3, p. 297, proof of Lemma 11.3).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=308), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.3, p. 297, first paragraph of the proof of Lemma 11.3; §10.2, p. 282, (10.13) and (10.15).
