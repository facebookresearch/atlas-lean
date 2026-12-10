# Asymptotic count of G-saturated structures

This page concerns how fast the weighted number of G-saturated homopolymer RNA secondary structures (structures that are locally optimal for the base stacking energy) grows with the sequence length $n$, for fixed hairpin and stem thresholds and a fixed weight per link.

**Setting.** A homopolymer secondary structure on $\{1,\dots,n\}$ is a noncrossing set of base pairs (links) $(i,j)$, $i<j$, with no base in two links, such that every hairpin loop contains at least $\theta \ge 0$ unpaired bases and every stem (maximal run of stacked links) satisfies a minimum-length threshold $\tau \ge 0$: a stem of $k+1$ stacked links has length $k$, and every stem has length at least $\tau$. The length of the structure is $n$, and its unpaired bases are also called free bases. With the **base stacking energy** $E(S) = -T(S)$, where $T(S)$ is the sum of the sizes of all stems, a structure is **G-saturated** (locally optimal for the stacking energy) if no valid link can be added that extends an existing stem. A structure is **saturated** (locally optimal for the Nussinov energy, $-1$ per link) if no link can be added at all. For $\tau>0$ the two notions coincide; for $\tau=0$ saturated structures form a strict subclass of G-saturated ones.

**Generating function.** Let $g(t,s)$ count G-saturated structures with at least one link, $t$ marking unpaired bases and $s$ marking links. With $u=t^{\theta}(1+t)$, $v=t/(1-t)$ and $x=s^{\tau+1}/(1-s)$ there is an auxiliary series $f(t,s)$ with

$$
f = Q(t,s,f), \qquad Q = u + 2vxf + \frac{1 + 2vx^2f^2(1+vxf)}{1 - xf - vx^2f^2} - 1 - xf,
$$

$$
g = \frac{xf\,\bigl(1 + 2v + (1+v)vxf\bigr)}{1 - xf - vx^2f^2}.
$$

Here $f(t,s)=F(u,v,x)$, where $F(u,v,x)$ is the generating function of rooted plane trees (possibly a single vertex) with some marked corners at inner nodes, such that each node with one child has exactly one marked corner and no two consecutive corners around a node are both marked. In $F$, $u$ marks leaves, $v$ marks marked corners and $x$ marks edges.

**Notation.** For a power series $h(t)$, $[t^n]\,h(t)$ is the coefficient of $t^n$ in $h(t)$. For sequences, $a_n \sim b_n$ means that $a_n/b_n \to 1$.

**Theorem.** Fix $p>0$ and give each structure weight $p^{\#\text{links}}$; let $g_p(t)$ be the weighted generating function by sequence length, that is, the sum over the structures $S$ of the class of $p^{\#\text{links}(S)}\,t^{n(S)}$, with $n(S)$ the length of $S$ ($g_p(t) = g(t,pt^2) + t/(1-t)$ for G-saturated structures). For all thresholds $\theta,\tau$ there are computable constants $c>0$ and $\gamma>0$ with
$$
[t^n]\,g_p(t) \sim c\,\gamma^n\,n^{-3/2}, \qquad n \to \infty .
$$
For G-saturated structures $\gamma>1$. The same asymptotic form holds for all secondary structures, again with $\gamma>1$, and for saturated structures with $\gamma>0$ (the source proves $\gamma>1$ only for general and G-saturated structures).

## Expansion

**Tree characterization (background, the source's Section 4.1 and Lemma 2).** Call a *segment* the (possibly empty) run of free bases between two consecutive linked bases, or between an end of the sequence and the nearest linked base. Collapsing each stem to a single link and each segment to an empty one and taking the planar dual gives a rooted plane tree whose edges are the stems, weighted by stem length (a stem of $k+1$ stacked links has length $k$), and whose corners are the segments, weighted by their numbers of free bases. Such a weighted tree with at least one edge is *admissible* if it comes from a valid structure: every non-root node with one child has at least one of its two incident corners of positive weight, every corner at a leaf has weight at least $\theta$, and every edge has weight at least $\tau$. Two corners at a vertex are *adjacent* if they lie on the two sides of one edge at that vertex (the two corners on either side of the root count as adjacent only when the root node has one child). G-saturated structures with at least one link are in bijection with the admissible weighted rooted plane trees in which every corner at a leaf has weight at most $\theta+1$ and no two adjacent corners both have strictly positive weight.

The plane-tree encoding turns the local optimality constraints into local conditions on corner weights, so the class is specified by a one-line algebraic equation $f=Q(t,s,f)$ with $Q$ rational with nonnegative coefficients. The Drmota–Lalley–Woods theorem (Theorem 3 of the source) then gives a square-root singularity at the unique $(t_0,y_0)$ solving $y=\Phi(t,y)$, $\Phi_y(t,y)=1$, hence $c\gamma^n n^{-3/2}$ with $\gamma = 1/t_0$; aperiodicity follows from explicit single-edge trees contributing to every length $n \ge 2\tau+\theta+3$, and $\gamma>1$ because $Q$ involves $1/(1-t)$, forcing $t_0<1$. Structures with no link contribute only $t/(1-t)$, which is negligible.

Taking $p=3/8$ makes $[t^n]g_{3/8}(t)$ the expected number of such structures on a uniformly random sequence in $\{A,C,G,U\}^n$ (weight $4$ per free base, $6$ allowed labelings out of $16$ per pair).

## Depends on

- [RNA secondary structure](../../nussinov-algorithm-for-rna-secondary-structure/is-structure.md)

## Proof depends on

- [RNA secondary structure](../../nussinov-algorithm-for-rna-secondary-structure/is-structure.md)

## Sources

- É. Fusy and P. Clote, "Combinatorics of locally optimal RNA secondary structures", arXiv:1112.4610 (2011), Section 5, Proposition 1, <https://doi.org/10.48550/arXiv.1112.4610>.
