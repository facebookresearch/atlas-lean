# Cost conventions for full join algorithms

For a full natural join $Q$ of $m\ge 1$ finite set relations $R_e$ on nonempty attribute sets covering $n\ge 1$ attributes, write $N_e=|R_e|$, $L=\sum_e N_e$ and $M=\max_e N_e$. Count operations on individual attribute values, comparisons and index accesses, including the cost of emitting the result. A subscript $Q$ on a running-time bound allows its constant to depend on the query, not the data. Distinguish these access assumptions:

- **Indexed prefix search.** Fix an attribute order. Index each relation in the induced order. A prefix fixes the earlier attributes of a relation and selects its list of distinct next values. Assume list lengths, enumeration and membership tests are available, with at most a logarithmic cost per lookup. An intersection can scan the smallest list and test its elements against the others. Account separately for constructing the indexes from raw relations.
- **Linear join operations.** Charge a binary join in proportion to the sizes of its two inputs and its output, counting the width of records separately when the query varies. Hashing uses an amortized cost assumption; comparison sorting can require an extra logarithmic factor.
- **Ordered trie iterators.** Start with the tries built in the induced order. At a level an iterator can inspect its current key or exhaustion, advance, or seek forward to the first key at least a given target. It can also open the child level below its current key and return to the parent level. Allow $O(\log(2+M))$ time for each advance, seek, opening of a child level and return to the parent, with constant-time inspection. Index construction is not an iterator operation.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)

## Proof depends on

None.

## Related results

- [Running time of Generic-Join in a fixed attribute order](indexed-generic-join-time.md)
- [Running time of the NPRR join algorithm](nprr-join-time.md)
- [Running time of Leapfrog Triejoin](leapfrog-triejoin-time.md)

## Expansion

A good expansion first checks each of the three access assumptions against the paper it is taken from, at the places given below. It then states each one as a separate definition, with the operations and their costs, so that the three running-time pages can each depend on the one they use.

## Sources

- H. Q. Ngo, *Worst-Case Optimal Join Algorithms: Techniques, Results, and Open Problems*, PODS 2018, [arXiv:1803.09930v3](https://arxiv.org/pdf/1803.09930v3), §5.1, Algorithm 3 and Theorem 5.1 (not read; unverified), for indexed prefix search.
- H. Q. Ngo, E. Porat, C. Ré and A. Rudra, *Worst-case Optimal Join Algorithms*, PODS 2012, [arXiv:1203.1952](https://arxiv.org/pdf/1203.1952), §2, footnote 3, for linear join operations, and Theorem 5.1 and Remark 5.2, for their use (not read; unverified).
- T. L. Veldhuizen, *Leapfrog Triejoin: A Simple, Worst-Case Optimal Join Algorithm*, ICDT 2014, [arXiv:1210.0481v5](https://arxiv.org/html/1210.0481v5), §3.1, for the operations of an iterator at one level and their costs, and §3.3, for opening a child level and returning to the parent (not read; unverified).
