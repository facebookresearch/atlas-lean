# Exact adjacency spectrum of $\mathrm{Cay}(S_4, S_{3\text{-cyc}})$ via Frobenius character ratios

Frobenius character ratios on the conjugacy class $S_{3\text{-cyc}}$ of all eight $3$-cycles in $S_4$ yield the exact adjacency spectrum $\{8^{(2)}, 0^{(18)}, (-4)^{(4)}\}$, where multiplicity $2$ of the top eigenvalue $8$ certifies the two disconnected components.

In $S_4$, the subset $S_{3\text{-cyc}}$ of all $8$ three-cycles is a single symmetric conjugacy class $C_{(3, 1)}$. Evaluating $\mu_\lambda = \frac{8}{d_\lambda} \chi_\lambda((1\,2\,3))$ with multiplicity $d_\lambda^2$ over the five irreducible representations $\lambda \vdash 4$ gives:

- $\lambda = (4)$ ($d = 1$): $\chi((1\,2\,3)) = 1$, $\mu = 8$, multiplicity $1$;
- $\lambda = (3, 1)$ ($d = 3$): $\chi((1\,2\,3)) = 0$, $\mu = 0$, multiplicity $9$;
- $\lambda = (2, 2)$ ($d = 2$): $\chi((1\,2\,3)) = -1$, $\mu = -4$, multiplicity $4$;
- $\lambda = (2, 1, 1)$ ($d = 3$): $\chi((1\,2\,3)) = 0$, $\mu = 0$, multiplicity $9$;
- $\lambda = (1, 1, 1, 1)$ ($d = 1$): $\chi((1\,2\,3)) = 1$, $\mu = 8$, multiplicity $1$.

Hence the $24 \times 24$ adjacency matrix of $\mathrm{Cay}(S_4, S_{3\text{-cyc}})$ has exact spectrum $\{8^{(2)}, 0^{(18)}, (-4)^{(4)}\}$; the multiplicity $2$ of the degree eigenvalue $8$ (arising from both the trivial and sign characters) reflects the two connected components $A_4$ and $S_4 \setminus A_4$ and zero spectral gap.

## Depends on

- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)

## Proof depends on

- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../symmetric-groups/conjugate-permutations-have-same-cycle-type.md)
- [Fourier transform of a class function at an irreducible representation](../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/fourier-eq-smul-one-of-is-class-function.md)
- [Sum of squares of the Wedderburn block sizes](../../../RepresentationTheory/finite-group-representations/characters-of-representations/wedderburn-sum-sq-eq-card.md)

## Sources

- L. Babai, *Spectra of Cayley graphs*, J. Combin. Theory Ser. B 27(2) (1979), 180–189, Section 3, [DOI: 10.1016/0095-8956(79)90079-0](https://doi.org/10.1016/0095-8956(79)90079-0).
- P. Diaconis, *Group Representations in Probability and Statistics*, IMS Lecture Notes–Monograph Series 11 (1988), Chapter 3, [DOI: 10.1214/lnms/1215467407](https://doi.org/10.1214/lnms/1215467407).
