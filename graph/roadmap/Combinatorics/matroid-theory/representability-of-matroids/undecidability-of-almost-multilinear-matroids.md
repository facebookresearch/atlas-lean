# Almost multilinear matroid representability is undecidable

No algorithm takes the rank table of a finite matroid $M=(E,r)$, always halts, and decides whether $M$ is almost multilinear (Corollary 9.18). Here the question is whether for every $\varepsilon>0$ there exist a field $K$, a finite-dimensional $K$-vector space $V$, subspaces $W_e\subseteq V$ for $e\in E$, and an integer $c\ge 1$ such that

$$
\max_{A\subseteq E}\left|r(A)-\frac{1}{c}\dim_K\!\left(\sum_{e\in A}W_e\right)\right|<\varepsilon.
$$

The maximum is over **all** subsets for the same choice of subspaces and scale. In this formulation no field is supplied; the approximating linear polymatroids may be over arbitrary fields. The paper's introductory Problem 1.3 instead includes a field $K$ with the input and asks for approximations over that field throughout; Theorem 1.4 states the undecidability of that problem.

The reduction uses a fixed finitely presented torsion-free sofic group with undecidable word problem. Given a word, name it by a generator and put the presentation in symmetric triangular form. The resulting extended subordinate family is finite and computable. A nonidentity word gives an almost multilinear member over $\mathbb C$; if any member is almost multilinear even allowing arbitrary fields, the word is nonidentity. Testing each matroid would therefore decide the word problem in that group.

## Depends on

- [Matroids](matroids-given-by-rank-functions.md)
- [Almost multilinearity over a field](almost-multilinear-matroids.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A finitely presented torsion-free sofic group with undecidable word problem](torsion-free-sofic-group-with-undecidable-word-problem.md)
- [A nontrivial generator of a torsion-free sofic group gives an almost multilinear matroid](nontrivial-sofic-generator-gives-almost-multilinear-matroid.md)
- [An almost multilinear extended subordinate matroid detects a nontrivial generator](almost-multilinear-matroid-detects-nontrivial-generator.md)

## Sources

- Lukas Kühne and Geva Yashfe, “On entropic and almost multilinear representability of matroids,” *Duke Mathematical Journal* 175 (2026), no. 8, 1363–1451, [doi:10.1215/00127094-2025-0047](https://doi.org/10.1215/00127094-2025-0047). In arXiv:2206.03465v3: Problem 1.3 and Theorem 1.4; Definition 2.4; Theorem 2.11; §3 following Definition 3.1; Theorems 9.16 and 9.17 and [Corollary 9.18](https://arxiv.org/html/2206.03465v3#S9.Thmtheorem18).
