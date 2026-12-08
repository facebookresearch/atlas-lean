# Exact adjacency eigenvalues of $\mathrm{Cay}(S_4, S_{\mathrm{all}})$ via Frobenius character ratios

Since the six transpositions $S_{\mathrm{all}}$ form a single conjugacy class in $S_4$, Frobenius character ratios give the exact adjacency spectrum $\{6^{(1)}, 2^{(9)}, 0^{(4)}, (-2)^{(9)}, (-6)^{(1)}\}$ of $\mathrm{Cay}(S_4, S_{\mathrm{all}})$, with normalized spectral gap $2/3$.

In $S_4$, the generating set $S_{\mathrm{all}}$ of all $6$ transpositions is a single symmetric conjugacy class $C_{(2,1^2)}$. Indexing the five complex irreducible representations of $S_4$ by partitions $\lambda \vdash 4$, their dimensions $d_\lambda$ and character values $\chi_\lambda((1\,2))$ give the adjacency eigenvalues $\mu_\lambda = \frac{6}{d_\lambda} \chi_\lambda((1\,2))$ with multiplicity $d_\lambda^2$:

- $\lambda = (4)$ (trivial): $d = 1$, $\chi((1\,2)) = 1$, $\mu = 6$, multiplicity $1$;
- $\lambda = (3, 1)$ (standard): $d = 3$, $\chi((1\,2)) = 1$, $\mu = 2$, multiplicity $9$;
- $\lambda = (2, 2)$: $d = 2$, $\chi((1\,2)) = 0$, $\mu = 0$, multiplicity $4$;
- $\lambda = (2, 1, 1)$: $d = 3$, $\chi((1\,2)) = -1$, $\mu = -2$, multiplicity $9$;
- $\lambda = (1, 1, 1, 1)$ (sign): $d = 1$, $\chi((1\,2)) = -1$, $\mu = -6$, multiplicity $1$.

Thus the $24 \times 24$ adjacency matrix $A$ of $\mathrm{Cay}(S_4, S_{\mathrm{all}})$ has minimal polynomial $A(A^2 - 4I)(A^2 - 36I) = A^5 - 40 A^3 + 144 A = 0$, exact spectrum $\{6^{(1)}, 2^{(9)}, 0^{(4)}, (-2)^{(9)}, (-6)^{(1)}\}$, and one-sided normalized spectral gap $1 - 2/6 = 2/3$ (the eigenvalue $-6$ reflects bipartiteness by permutation sign).

## Depends on

- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)

## Proof depends on

- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../symmetric-groups/conjugate-permutations-have-same-cycle-type.md)
- [Fourier transform of a class function at an irreducible representation](../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/fourier-eq-smul-one-of-is-class-function.md)
- [Fourier transform of the random-transposition measure](../../../Probability/random-walks/random-walks-on-finite-groups/fourier-random-transposition.md)
- [Sum of squares of the Wedderburn block sizes](../../../RepresentationTheory/finite-group-representations/characters-of-representations/wedderburn-sum-sq-eq-card.md)

## Sources

- P. Diaconis and M. Shahshahani, *Generating a random permutation with random transpositions*, Z. Wahrsch. Verw. Gebiete 57(2) (1981), 159–179, Corollary 1 and Section 2, [DOI: 10.1007/bf00535487](https://doi.org/10.1007/bf00535487).
- P. Diaconis, *Group Representations in Probability and Statistics*, IMS Lecture Notes–Monograph Series 11 (1988), Chapter 3, Section D, [DOI: 10.1214/lnms/1215467407](https://doi.org/10.1214/lnms/1215467407).
