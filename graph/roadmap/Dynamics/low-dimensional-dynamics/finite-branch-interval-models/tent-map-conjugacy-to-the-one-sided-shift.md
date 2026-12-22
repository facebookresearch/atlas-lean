# Conjugacy of the tent-map survivor to the one-sided shift

Let $a>2$. Give the survivor set $K$ of the real tent map $T_a$ its topology from $\mathbb R$, and equip the binary sequence space with the metric $d(s,t)=\sum_{j\ge0}2^{-j}|s_j-t_j|$. The branch itinerary $h$ is a homeomorphism from $K$ onto this sequence space, and it intertwines the restricted tent map with the one-sided left shift $\sigma$:

$$
h(T_a(x))=\sigma(h(x))\qquad(x\in K).
$$

## Depends on

- [The real tent map with slope parameter greater than two](real-tent-map-above-slope-two.md)
- [Finite and infinite survival sets of the tent map](survival-sets-of-the-tent-map.md)
- [Invariance and escape for the real tent map](invariance-and-escape-for-the-real-tent-map.md) (the restriction to the survivor set)
- [Binary itinerary of a tent-map survivor](binary-itinerary-of-a-tent-map-survivor.md)
- [Distance between one-sided binary itineraries](distance-between-one-sided-binary-itineraries.md)
- [The Cantor space $\{0,1\}^{\mathbb{N}}$](../../topological-symbolic-dynamics/orbit-equivalence-of-cantor-minimal-systems/cantor-space.md)
- [The one-sided left shift](../../ergodic-theory/mixing/shift.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [Intervals of finite tent-map itineraries](intervals-of-finite-tent-map-itineraries.md)

## Expansion

- Prove that if $I_n=[u_n,v_n]$ for $n=0,1,\ldots$, with $u_n,v_n\in\mathbb R$, $u_n\le v_n$, and $I_{n+1}\subseteq I_n$, then $\bigcap_{n\ge0}I_n$ is nonempty (used without proof in Teschl, 2012, Section 11.4, p. 301, at (11.26)).
- Prove that if $I_n=[u_n,v_n]$ for $n=0,1,\ldots$, with $u_n,v_n\in\mathbb R$, $u_n\le v_n$, and $I_{n+1}\subseteq I_n$, then $\bigcap_{n\ge0}I_n$ has at most one point when $v_n-u_n\to0$ as $n\to\infty$ (used without proof in Teschl, 2012, Section 11.4, p. 301, at (11.26)).
- Prove that for every $x\in K$ and every nonnegative integer $n$, there exists $\delta>0$ such that every $y\in K$ with $|x-y|<\delta$ satisfies $h(x)_j=h(y)_j$ for $0\le j\le n$ (Teschl, 2012, Section 11.4, p. 301, after (11.26)).
- Prove that for every $\varepsilon>0$, there exists a nonnegative integer $n$ such that $d(s,t)<\varepsilon$ for all binary sequences $s,t$ satisfying $s_j=t_j$ for $0\le j\le n$ (Teschl, 2012, Section 11.4, p. 301, after (11.26)).
- Prove that for every nonnegative integer $n$, there exists $\varepsilon>0$ such that all binary sequences $s,t$ with $d(s,t)<\varepsilon$ satisfy $s_j=t_j$ for $0\le j\le n$ (Teschl, 2012, Section 11.4, p. 301, after (11.26)).
- Prove that for every nonnegative integer $n$ and all $x,y\in K$, equality $h(x)_j=h(y)_j$ for $0\le j\le n$ implies $|x-y|\le a^{-(n+1)}$ (Teschl, 2012, Section 11.4, p. 301, after (11.26)).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=312), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.4, pp. 300–301, (11.23)–(11.26) and Theorem 11.5.

## Related topics

- [The full tent and the quadratic map at four](tent-and-quadratic-at-four.md)
- [The quadratic survivor beyond parameter four](separated-quadratic-survivors.md)
