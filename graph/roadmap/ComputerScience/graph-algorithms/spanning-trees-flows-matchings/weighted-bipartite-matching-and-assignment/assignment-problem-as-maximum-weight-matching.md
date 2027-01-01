# The assignment problem as a maximum-weight bipartite matching problem

Let $n \ge 1$, let $c = (c_{ij})$ be a real $n \times n$ cost matrix, and let $K = \max_{i,j} c_{ij}$. Form the complete bipartite graph $K_{n,n}$ with rows $1, \dots, n$ on one side and columns $1', \dots, n'$ on the other, and give the edge $\{i, j'\}$ the weight $K - c_{ij} \ge 0$. Then, for every permutation $\sigma$ of $\{1, \dots, n\}$, the perfect matching $\{\{i, \sigma(i)'\} : 1 \le i \le n\}$ has maximum weight among all matchings of this graph exactly when $\sigma$ minimizes $\sum_{i=1}^n c_{i\tau(i)}$ over all permutations $\tau$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The source sets up the problem for $m$ machines and $n$ jobs with costs $k_{i,j}$, takes $K$ to be the largest cost, gives the edge between machine $i$ and job $j$ the weight $K - k_{i,j}$ in the complete bipartite graph with colour classes of sizes $m$ and $n$, and says that a maximum-weight matching corresponds to an optimum assignment (§3.5, Application 3.2, pp. 48–49).

Other pages state these related results. [The Hungarian method for maximum-weight bipartite matching](hungarian-method-for-maximum-weight-bipartite-matching.md) computes a maximum-weight matching of this graph. That matching need not be perfect: for $n = 1$ the empty matching ties with the single edge, of weight $0$. So take a matching of maximum weight among the perfect ones, or extend the computed matching to a perfect one by further edges, which then have weight $0$. [Dual certificate for the assignment problem](dual-certificate-for-the-assignment-problem.md) certifies that a permutation is a minimum-cost assignment.

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, version of 23 March 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §3.5, Application 3.2, pp. 48–49: the reduction by the weights $K - k_{i,j}$ with $K$ the largest cost, and the correspondence between maximum-weight matchings and optimum assignments, here for $m = n$.
