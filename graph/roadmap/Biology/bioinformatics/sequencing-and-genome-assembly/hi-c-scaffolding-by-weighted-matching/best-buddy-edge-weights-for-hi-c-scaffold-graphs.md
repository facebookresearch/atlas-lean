# Best-buddy edge weights for Hi-C scaffold graphs

Represent each contig by two nodes, its beginning $B$ and end $E$ (the halves of the contig on
either side of its midpoint), and let $V$ be the set of contig ends. For ends $u, v$
let $N(u, v)$ be the number of Hi-C read pairs with one read on each, and let $C(u)$ be the
number of restriction-enzyme cut sites on the contig carrying $u$. The **normalized Hi-C weight** is

$$W(u, v) \;=\; \frac{N(u, v)}{C(u) + C(v)},$$

with the convention $x/0 = 0$, so that $W(u, v) = 0$ when $C(u) + C(v) = 0$. The **best-buddy
weight** of the edge $\{u, v\}$ is its weight divided by the supremum of the competing weights,

$$\mathrm{BB}(u, v) \;=\; \frac{W(u, v)}{\sup\bigl\{ W(x, y) : \{x, y\} \ne \{u, v\},\ \{x, y\} \cap \{u, v\} \ne \varnothing \bigr\}},$$

the supremum over the edges $\{x, y\}$ between ends of different contigs, other than $\{u, v\}$,
that meet $\{u, v\}$. The formula takes any pair of ends $u,v$, even on the same contig or with
$u=v$. Only the competing pairs must join different contigs. The supremum is read as $0$ when this set is empty or unbounded above (the
latter only with infinitely many ends); with finitely many ends and at least one competing edge it
is a maximum. With $x/0 = 0$, $\mathrm{BB}(u, v) = 0$ when the supremum is $0$, which for finitely
many ends happens exactly when no competing edge at $u$ or $v$ has positive weight, a case the
source does not specify.

## Remarks

The source's claims beyond the statement above. Ghurye and coauthors compare edges locally because the strongest contact across the whole graph need not give the right order or orientation. They retain edges with $\mathrm{BB}>1$ and remove used edges before the next round (Methods, "Scaffold graph construction"). For the matching result and the operation count given the two largest incident weights at each node, see [Retained best-buddy edges form a matching and are computed in linear time](best-buddy-weight-spec.md).

## Sources

- J. Ghurye, A. Rhie, B. P. Walenz et al., "Integrating Hi-C links with assembly graphs for chromosome-scale assembly", *PLoS Computational Biology* 15 (2019) e1007273, <https://doi.org/10.1371/journal.pcbi.1007273> (PMC6719893), Methods, "Scaffold graph construction" (definitions of $W(u,v)$ and $\mathrm{BB}(u,v)$, retention of edges with $\mathrm{BB} > 1$, iterations).
