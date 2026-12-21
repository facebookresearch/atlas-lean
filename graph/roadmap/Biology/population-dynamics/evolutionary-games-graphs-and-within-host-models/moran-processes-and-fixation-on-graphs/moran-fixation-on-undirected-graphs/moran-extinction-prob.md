# Extinction probability of the Moran process on a digraph

Let `adj` be the arc relation
of a digraph $G$ on the finite vertex set $V$ with $n$ vertices, and $P$ the matrix
`Domains.Biology.Ecology.BdDbMoran.bdMatrix` of the unit arc weights with mutant fitness $r$: in
one step a vertex is chosen with weight proportional to its fitness, $r$ for a mutant and $1$ for
a non-mutant, and its type is copied onto a uniformly random out-neighbour. Then
`moranExtinctionProb adj r` is the average over the vertices $v$ of `extinctionProbFrom P {v}`,
the sum of these $n$ values divided by $n$, which is $0$ when $V$ is empty, with $x/0$ read as
$0$. When $r > 0$ and every vertex has an out-neighbour, this is the probability $\ell_r(G)$ that
the process started from one mutant at a uniformly random vertex reaches the state with no
mutant.

## Sources

- introduced here, for the extinction probability $\ell_r(G) = \frac{1}{n} \sum_v \ell_r(v)$ of L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister, *Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019) 73–93, numbering of arXiv:1611.04209v4 (the version read), §1 and §2, which is defined there for strongly connected digraphs and $r > 0$.
