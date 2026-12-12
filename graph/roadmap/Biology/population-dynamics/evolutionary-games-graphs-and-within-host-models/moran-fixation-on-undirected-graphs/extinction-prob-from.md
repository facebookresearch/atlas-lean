# Extinction probability from a mutant set

For a real matrix $P$ indexed by the mutant sets
of the finite vertex set $V$, `extinctionProbFrom P S` is the limit as $n \to \infty$ of the entry
$P^n(S, \emptyset)$ of the $n$-th power of $P$ at the state $\emptyset$ with no mutant, with an
unspecified value where the limit does not exist. When $P$ is a stochastic matrix and $\emptyset$
is absorbing ($P(\emptyset, \emptyset) = 1$), $P^n(S, \emptyset)$ is the probability that the
process started from $S$ has gone extinct within $n$ steps, and the limit is the probability that
it ever goes extinct.

## Sources

- introduced here, for the extinction probability $\ell_r(U)$ from a set $U$ of mutants of L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister, *Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019) 73–93, numbering of arXiv:1611.04209v4 (the version read), §2, which is defined there for the Moran process on a strongly connected digraph.
