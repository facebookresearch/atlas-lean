# Detecting a five-taxon triangle and testing its hybrid location

Consider the [five-taxon tree and its central triangles](five-taxon-triangle-concordance-factors.md).
The candidates are the tree $T$ with cherries $a_1,a_2$ and $b_1,b_2$ and remaining leaf $c$, and the
three binary semidirected networks with the central vertex expanded into a triangle. The hybrid vertex
leads to the $a$-cherry in $N_a$, the $b$-cherry in $N_b$ and the singleton $c$ in $N_c$.

Use one sample per taxon under the network multispecies coalescent with independent inheritance,
positive tree-edge lengths, nonnegative hybrid-edge lengths and hybrid inheritance probabilities
strictly between $0$ and $1$. As in the [five-taxon concordance factors](five-taxon-triangle-concordance-factors.md),
let $P,Q,R$ be the gene quartet probabilities for $a_1b_1\mid a_2c$, $a_1b_1\mid b_2c$ and
$a_1b_1\mid a_2b_2$, respectively. Form

$$
f_{abc}=3PQ-R.
$$

For generic parameters on each topology (outside a Lebesgue-null set in the coordinates given by
one edge probability per edge and one inheritance probability per hybrid node):

- $f_{abc}=0$ if and only if the topology is $T$.
- $f_{abc}<0$ restricts the topology to $N_a$ or $N_b$.
- The positive sign $f_{abc}>0$ occurs on each of $N_a,N_b,N_c$ and so does not exclude any of the three hybrid locations.

In fact $N_a$ and $N_b$ give the same value of $f_{abc}$ when their parameters correspond under
interchange of the $a$ and $b$ labels. On $N_a$ the set of parameters giving $f_{abc}<0$ and the
set giving $f_{abc}>0$ both have positive measure.

## Depends on

- [Five-taxon topologies, parameters and quartet coordinates](five-taxon-triangle-concordance-factors.md)
- [Level-1 cycles and edge probabilities](level-1-two-cycles-not-identifiable.md)
- [Gene-tree topology weights under independent inheritance](fixed-network-coalescent/network-gene-tree-weight.md)
- [Quartet concordance factors](quartet-concordance-factors-depend-only-on-the-unrooted-quartet-network.md)

## Proof depends on

- [Quartet concordance factors for a five-taxon tree and its central triangles](five-taxon-triangle-concordance-factors.md)
- [Zero sets of nonzero polynomials have measure zero](../../../MeasureTheory/lebesgue-measure/null-sets/zero-sets-of-polynomials/measure-set-of-eval-eq-zero-of-ne-zero.md)

## Sources

- E. S. Allman, H. Baños, M. Garrote-Lopez and J. A. Rhodes, [*Identifiability of Level-1 Species Networks from Gene Tree Quartets*](https://pmc.ncbi.nlm.nih.gov/articles/PMC11272829/), *Bulletin of Mathematical Biology* 86 (2024), 110, §§2–3, Fig. 5, Eq. (2), Theorem 7 and Proposition 8 with its proof.
