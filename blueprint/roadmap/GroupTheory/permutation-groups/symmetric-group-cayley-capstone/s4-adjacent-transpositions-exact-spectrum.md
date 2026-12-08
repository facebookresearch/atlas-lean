# Exact adjacency spectrum of $\mathrm{Cay}(S_4, S_{\mathrm{adj}})$

Decomposing the regular representation of $S_4$ over its five irreducible representations yields the exact adjacency spectrum of $\mathrm{Cay}(S_4, S_{\mathrm{adj}})$ and one-sided normalized spectral gap $(2 - \sqrt{2})/3$.

For $S_{\mathrm{adj}} = \{(1\,2), (2\,3), (3\,4)\} \subseteq S_4$, the adjacency operator on $\mathbb{C}[S_4]$ decomposes into blocks $M_\lambda = \sum_{s \in S_{\mathrm{adj}}} \rho_\lambda(s)$ acting with multiplicity $d_\lambda$ on each irreducible representation $\rho_\lambda$ ($\lambda \vdash 4$):

- $\lambda = (4)$ ($d = 1$): eigenvalue $3$ (multiplicity $1$);
- $\lambda = (3, 1)$ ($d = 3$): eigenvalues $1 + \sqrt{2},\ 1,\ 1 - \sqrt{2}$ (each multiplicity $3$);
- $\lambda = (2, 2)$ ($d = 2$): eigenvalues $\sqrt{3},\ -\sqrt{3}$ (each multiplicity $2$);
- $\lambda = (2, 1, 1)$ ($d = 3$): eigenvalues $-1 + \sqrt{2},\ -1,\ -1 - \sqrt{2}$ (each multiplicity $3$);
- $\lambda = (1, 1, 1, 1)$ ($d = 1$): eigenvalue $-3$ (multiplicity $1$).

Thus $\mathrm{Cay}(S_4, S_{\mathrm{adj}})$ has second-largest adjacency eigenvalue $1 + \sqrt{2}$ and one-sided normalized spectral gap

$$1 - \frac{1 + \sqrt{2}}{3} = \frac{2 - \sqrt{2}}{3} \approx 0.1953,$$

less than one-third of the normalized spectral gap $2/3$ of $\mathrm{Cay}(S_4, S_{\mathrm{all}})$.

## Depends on

- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)

## Proof depends on

- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Sum of squares of the Wedderburn block sizes](../../../RepresentationTheory/finite-group-representations/characters-of-representations/wedderburn-sum-sq-eq-card.md)
- [Fourier transform at a representation](../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/fourier.md)

## Sources

- L. Babai, *Spectra of Cayley graphs*, J. Combin. Theory Ser. B 27(2) (1979), 180–189, Section 3, [DOI: 10.1016/0095-8956(79)90079-0](https://doi.org/10.1016/0095-8956(79)90079-0).
- P. Diaconis, *Group Representations in Probability and Statistics*, IMS Lecture Notes–Monograph Series 11 (1988), Chapter 3, [DOI: 10.1214/lnms/1215467407](https://doi.org/10.1214/lnms/1215467407).
- T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli, *Harmonic Analysis on Finite Groups*, Cambridge University Press (2008), Chapter 3, [DOI: 10.1017/cbo9780511619823](https://doi.org/10.1017/cbo9780511619823).
