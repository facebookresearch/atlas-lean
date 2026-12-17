# Transitivity and dense periodic points imply sensitive dependence

Let $f:X\to X$ be continuous on an infinite metric space $(X,d)$. Assume that $f$ is topologically transitive and its periodic points are dense. Then $f$ has sensitive dependence on initial conditions: a single $\delta>0$ works for all $x\in X$ and $\varepsilon>0$, in the sense that some $y$ with $d(x,y)<\varepsilon$ satisfies $d(f^n(x),f^n(y))>\delta$ for some positive integer $n$.

## Depends on

- [Open-set transitivity for a map of a metric space](open-set-transitivity-of-a-map.md)
- [Devaney chaos on an infinite metric space](devaney-chaos-on-an-infinite-metric-space.md)
- [Sensitive dependence for a map of a metric space](sensitive-dependence-for-a-metric-map.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [A set is dense iff it meets every nonempty basis element](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md)
- [Preperiodic point of a given type](../preperiodic-points-and-grand-orbits/is-preperiodic-pt-of-type.md) (type $(0,m)$ for a positive period $m$)

## Proof depends on

- [A periodic orbit uniformly far from each point](a-periodic-orbit-uniformly-far-from-each-point.md)
- [Open-set transitivity for a map of a metric space](open-set-transitivity-of-a-map.md)
- [A set is dense iff it meets every nonempty basis element](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md)
- [Preperiodic point of a given type](../preperiodic-points-and-grand-orbits/is-preperiodic-pt-of-type.md) (type $(0,m)$ for a positive period $m$)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Expansion

- Define, for $\delta>0$, a periodic point $q\in X$ and a positive integer $n$, the set $V=\bigcap_{i=0}^{n-1}(f^i)^{-1}(B_\delta(f^i(q)))$, where $f^i$ is the $i$-th iterate of $f$, with $f^0=\mathrm{id}_X$, and $B_\delta(a)$ is the [open ball](../../../Topology/metric-spaces/metric-open-ball.md) of radius $\delta$ about $a\in X$ (Teschl, 2012, Section 11.3, p. 297, proof of Lemma 11.3).
- Prove that $f^i:X\to X$ is [continuous](../../../Topology/topological-spaces/continuous-map.md) for every integer $i\ge0$ (used without proof in Teschl, 2012, Section 11.3, p. 297, proof of Lemma 11.3).
- Prove that $(f^i)^{-1}(B_\delta(f^i(q)))$ is open in $X$ for every integer $i$ with $0\le i<n$ (used without proof in Teschl, 2012, Section 11.3, p. 297, proof of Lemma 11.3).
- Prove that $V$ is open in $X$ (used without proof in Teschl, 2012, Section 11.3, p. 297, proof of Lemma 11.3).
- Prove that $q\in V$ (used without proof in Teschl, 2012, Section 11.3, p. 297, proof of Lemma 11.3).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=308), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.3, p. 297, Lemma 11.3, with the definitions on pp. 295–296.
