# Lovász's polynomial algorithm for linear matroid parity

The linear matroid parity problem asks for the largest number of given pairs of vectors whose union is linearly independent. Lovász showed it is solvable in polynomial time, and Gabow and Stallmann gave an augmenting-path algorithm, generalizing both bipartite matching and matroid intersection.

**Theorem (Lovász, 1981; Gabow and Stallmann, 1986).** Let $\mathbb{F}$ be a field, $r \ge 1$, and let $(a_1, b_1), \dots, (a_m, b_m)$ be $m$ pairs of vectors in $\mathbb{F}^{r}$. Call $P \subseteq \{1, \dots, m\}$ a *parity set* if the $2|P|$ vectors $a_i, b_i$ ($i \in P$) are linearly independent (in particular pairwise distinct). There is a deterministic algorithm that, given the vectors, outputs a parity set of maximum cardinality using a number of field operations (additions, subtractions, multiplications, divisions and equality tests in $\mathbb{F}$) bounded by a polynomial in $m$ and $r$.

## Expansion

Matroid parity contains matroid intersection (take $\mathbb{F}^{r} = \mathbb{F}^{r_1} \oplus \mathbb{F}^{r_2}$ and pair the images of an element in the two representations) and graph matching (pair the incidence vectors of an edge's endpoints in a free matroid), so the algorithm combines augmenting paths for intersection with blossom contraction for matching. Gabow and Stallmann maintain a current parity set and search an exchange structure for an augmenting path, which increases the number of pairs by one; when the search meets a *blossom*, an odd alternating structure of pairs, it is contracted by projecting the vector space along a suitable subspace, generalizing Edmonds' blossom shrinking. When no augmenting path exists, the search produces a subspace and a partition of the pairs witnessing optimality through Lovász's min–max theorem for linear matroid parity, which expresses the maximum as a minimum over subspaces and partitions of the pairs. Each search uses polynomially many rank computations by Gaussian elimination over $\mathbb{F}$, and there are at most $r/2$ augmentations.

A formalization needs linear independence and rank over a field with Gaussian elimination, the reduction of matching and matroid intersection to parity as test cases, the augmenting-path and blossom-contraction lemmas, and Lovász's min–max theorem as the optimality certificate.

Key unstated prerequisites needed before this node is ready for formalization:

- Rank and linear independence over $\mathbb{F}$ computed by Gaussian elimination in $O(r^{2}(m+r))$ field operations.
- Augmenting path lemma: a valid augmenting path with respect to a parity set yields a parity set with one more pair.
- Blossom contraction: projecting the space along the span of a blossom preserves the maximum parity size up to the blossom's contribution.
- Lovász's min–max theorem for linear matroid parity (maximum parity set size as a minimum over subspaces and partitions of the pairs), certifying optimality when no augmenting path exists.

## Depends on

None.

## Proof depends on

- [Matroid intersection by augmenting paths](../matroid-intersection-by-augmenting-paths.md)
- [Edmonds' matroid intersection theorem](../../../Combinatorics/matroid-theory/matroid-intersection-theorem/edmonds-matroid-intersection.md)

## Sources

- L. Lovász, "The matroid matching problem", in *Algebraic Methods in Graph Theory*, Colloquia Mathematica Societatis János Bolyai 25, North-Holland (1981), 495–517, [zbMATH 0478.05027](https://zbmath.org/?q=an:0478.05027) (polynomial-time solvability of linear matroid parity; no DOI).
- H. N. Gabow and M. Stallmann, "An augmenting path algorithm for linear matroid parity", Combinatorica 6(2) (1986), 123–150, [https://doi.org/10.1007/bf02579169](https://doi.org/10.1007/bf02579169) (main result, as stated in the abstract: an augmenting path algorithm solving linear matroid parity in polynomial time).
