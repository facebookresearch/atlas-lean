# Greedy tree path lengths dominate root distances

This page is about the balanced greedy tree, a rule for growing model dendrites that attaches carrier points one at a time to a tree rooted at the soma. It compares each point's path length along the tree with its straight-line distance to the root, for any balancing factor.

**Setting.** Let $r \in \mathbb{R}^d$ be a root (the soma) and $P = \{p_1, \dots, p_m\} \subset \mathbb{R}^d \setminus \{r\}$ a finite set of distinct carrier points (target locations drawn from the density profile of the neuron's spanning field). Fix a balancing factor $\mathrm{bf} \ge 0$. The *balanced greedy tree* is built as follows. Start with the tree $T_0$ whose only node is $r$, with path length $\mathrm{PL}(r) = 0$. At step $j$, for every unconnected point $p$ and every tree node $v$ define

$$c(p, v) = \|p - v\| + \mathrm{bf}\cdot\bigl(\mathrm{PL}(v) + \|p - v\|\bigr),$$

the wiring cost of the new segment plus $\mathrm{bf}$ times the path length from the root to $p$ through $v$. Here $\|\cdot\|$ is the Euclidean norm. Choose a pair $(p, v)$ minimizing $c$, add the edge $v \to p$, set $\mathrm{PL}(p) = \mathrm{PL}(v) + \|p - v\|$, and repeat until all points are connected. The result is a tree rooted at $r$, directed away from the root. So $\mathrm{PL}(p)$ is the total length of the tree's edges on the path from $r$ to $p$. A root-to-point path is *straight* when it lies along the segment from $r$ to $p$.

**Proposition.** Fix any $\mathrm{bf} \ge 0$. In every output tree, $\mathrm{PL}(p) \ge \|p - r\|$ for all $p$, with equality for all $p$ exactly when every root-to-point path is straight.

## Depends on

None.

## Proof depends on

None.

## Expansion

This is the triangle inequality applied along the path.

## Sources

- H. Cuntz, F. Forstner, A. Borst, M. Häusser, "One rule to grow them all: a general theory of neuronal branching and its practical application", PLoS Computational Biology 6 (2010) e1000877, Results, discussion of Figure 7 (path lengths along the tree kept close to direct Euclidean distances), <https://doi.org/10.1371/journal.pcbi.1000877> (PMC2916857).
