# Stellate limit of the balanced greedy tree

This page is about the balanced greedy tree, a rule for growing model dendrites that attaches carrier points one at a time to a tree rooted at the soma. It asks what shape the tree takes when the balancing factor, the weight on path length to the root, is made large.

**Setting.** Let $r \in \mathbb{R}^d$ be a root (the soma) and $P = \{p_1, \dots, p_m\} \subset \mathbb{R}^d \setminus \{r\}$ a finite set of distinct carrier points (target locations drawn from the density profile of the neuron's spanning field). Fix a balancing factor $\mathrm{bf} \ge 0$. The *balanced greedy tree* is built as follows. Start with the tree $T_0$ whose only node is $r$, with path length $\mathrm{PL}(r) = 0$. At step $j$, for every unconnected point $p$ and every tree node $v$ define

$$c(p, v) = \|p - v\| + \mathrm{bf}\cdot\bigl(\mathrm{PL}(v) + \|p - v\|\bigr),$$

the wiring cost of the new segment plus $\mathrm{bf}$ times the path length from the root to $p$ through $v$. Here $\|\cdot\|$ is the Euclidean norm. Choose a pair $(p, v)$ minimizing $c$, add the edge $v \to p$, set $\mathrm{PL}(p) = \mathrm{PL}(v) + \|p - v\|$, and repeat until all points are connected. The result is a tree rooted at $r$, directed away from the root. For $q \in P$, $[r, q]$ denotes the closed line segment from $r$ to $q$.

**Proposition.** Suppose no carrier point lies on a segment $[r, q]$ with $q \in P$ another carrier point. Then there is $\mathrm{bf}_0 < \infty$ such that for every $\mathrm{bf} > \mathrm{bf}_0$ the output is the star in which every $p \in P$ is joined directly to $r$; it minimizes $\sum_p \mathrm{PL}(p)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

While every connected node is joined to $r$, $\mathrm{PL}(v) = \|v - r\|$. For $v \neq r$ the general-position hypothesis gives a uniform gap $\eta = \min_{p \ne v} (\|p - v\| + \|v - r\| - \|p - r\|) > 0$ over the finite set. With $D = \max_{p, v} \|p - v\|$,

$$c(p, v) - c(p, r) = (1 + \mathrm{bf})(\|p - v\| - \|p - r\|) + \mathrm{bf}\,\|v - r\| \ge \mathrm{bf}\,\eta - D,$$

which is positive once $\mathrm{bf} > D/\eta$, so by induction every point attaches to the root. Higher $\mathrm{bf}$ gives more stellate trees, whose sub-trees are more strongly segregated electrotonically.

## Sources

- H. Cuntz, F. Forstner, A. Borst, M. Häusser, "One rule to grow them all: a general theory of neuronal branching and its practical application", PLoS Computational Biology 6 (2010) e1000877, Results, "Optimized graphs for implementing Cajal's laws" (Fig. 2B, right), <https://doi.org/10.1371/journal.pcbi.1000877> (PMC2916857).
