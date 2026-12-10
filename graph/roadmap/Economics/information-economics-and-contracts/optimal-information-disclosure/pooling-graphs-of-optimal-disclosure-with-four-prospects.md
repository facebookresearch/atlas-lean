# Pooling graphs of optimal disclosure with four prospects

In the setting of [generic optimal disclosure](generic-optimal-disclosure-pools-baits-with-switches.md), suppose there are four prospects and that a profit-maximizing disclosure rule pools every prospect, so that there are no isolated prospects. Its *pooling graph* has the prospects as vertices and an edge between $i$ and $j$ whenever some signal sent with positive probability has pool $\{i, j\}$. Then the pooling graph is one of the following:

1. *fan*: one bait and three switches, or three baits and one switch, with the single prospect of its kind joined to each of the other three (three edges);
2. *two lines*: two baits and two switches, each joined to exactly one prospect of the other kind (two edges);
3. *zigzag*: two baits and two switches forming a path through all four prospects (three edges);
4. *cycle*: two baits and two switches, each joined to both prospects of the other kind (four edges).

## Proof sketch

By generic optimal disclosure every edge joins a bait to a switch, and since no prospect is isolated, every prospect has at least one edge, so there is at least one bait and one switch. With one prospect of one kind and three of the other, each of the three must be joined to the single one, which is the fan. With two of each, the graph is a bipartite graph between two pairs without isolated vertices; it has two, three or four edges, and these are exactly the two-lines, zigzag and cycle graphs.

## Depends on

- [Generic optimal disclosure pools baits with switches](generic-optimal-disclosure-pools-baits-with-switches.md)

## Proof depends on

- [Generic optimal disclosure pools baits with switches](generic-optimal-disclosure-pools-baits-with-switches.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section IV, Example 2 and Figure 3. This page states that every optimal pooling graph is one of the four patterns. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
