# COVERING BY CLIQUES as a decision problem

The COVERING BY CLIQUES decision problem accepts a bitstring $x$ exactly when $x$ decodes, under the canonical bitstring encoding of instances, to a well-formed, feasible instance of COVERING BY CLIQUES; it rejects every bitstring that does not decode to an instance.

The same language is INTERSECTION GRAPH BASIS ([GT59]) as a decision problem: both use the same graph on the same encoded triple, the same validation, decoder and rejection branch, and the edges of a graph can be covered by at most $K$ cliques exactly when it is the intersection graph of subsets of a set of at most $K$ elements (Erdős, Goodman and Pósa 1966; not proved here), so they accept exactly the same bitstrings.

## Sources

- P. Erdős, A. W. Goodman and L. Pósa, "The representation of a graph by set intersections", Canadian Journal of Mathematics 18 (1966), 106-112, doi:10.4153/CJM-1966-014-3, §3, p. 108: a cover of a graph by $N$ complete subgraphs gives a representation by subsets of an $N$-element set, and conversely (Theorem 3).
