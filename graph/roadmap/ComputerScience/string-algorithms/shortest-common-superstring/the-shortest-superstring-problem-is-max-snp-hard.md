# The shortest superstring problem is MAX SNP-hard

The shortest common superstring problem, which asks for a [common superstring](shortest-superstring-greedy/is-superstring.md) of a given finite
set of strings of minimum length [$\mathrm{OPT}(S)$](shortest-superstring-greedy/opt-length.md), is MAX SNP-hard: every problem in the class
[MAX SNP](../../../TheoryOfComputation/pcp-and-inapproximability/approximability-of-max-3sat/maxsnpproblem.md)
[L-reduces](../../../TheoryOfComputation/pcp-and-inapproximability/approximability-of-max-3sat/lreduces.md) to it. The
L-reduction is from the problem of finding a shortest Hamiltonian path in a directed graph of bounded degree with all
distances equal to $1$ or $2$.

## Depends on

- [Is Superstring](shortest-superstring-greedy/is-superstring.md)
- [Opt Length](shortest-superstring-greedy/opt-length.md)
- [L-reductions](../../../TheoryOfComputation/pcp-and-inapproximability/approximability-of-max-3sat/lreduces.md)
- [MAXSNP problems](../../../TheoryOfComputation/pcp-and-inapproximability/approximability-of-max-3sat/maxsnpproblem.md)

## Remarks

The source's claims beyond the statement above. Blum, Jiang, Li, Tromp and Yannakakis write: "Since the strings in the above
L-reduction have bounded length (4), the reduction applies also to the maximization version of the superstring problem
[15, 16]. That is, maximizing the total compression is also MAX SNP-hard" (Sec. 7, p. 20). They credit the hardness of the
restricted Hamiltonian path problem to Papadimitriou and Yannakakis: "It was shown in [12] that the TSP(1,2) problem (even
for this restricted version) is MAX SNP-hard" (Sec. 7, p. 19).

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 7, the definition of L-reductions and MAX SNP-hardness, and Theorem 18 with its proof, pp. 18–20.
