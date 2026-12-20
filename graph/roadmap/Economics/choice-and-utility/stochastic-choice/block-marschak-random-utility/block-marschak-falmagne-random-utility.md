# Block–Marschak–Falmagne random utility characterization

A random choice rule on a finite set of alternatives is a random utility rule if and only if all of its Block–Marschak polynomials are nonnegative.

**Setting.** Let $X$ be a finite nonempty set, $\mathcal{M}$ its set of nonempty menus, and let random choice rules, random utility rules and the Block–Marschak polynomials $q(x, A)$ be as defined for random utility.

**Theorem (Block–Marschak 1960; Falmagne 1978).** A random choice rule $p$ on $X$ is a random utility rule if and only if

$$q(x, A) = \sum_{B \in \mathcal{M},\ A \subseteq B} (-1)^{\lvert B \setminus A \rvert}\, p(x, B) \ge 0 \quad \text{for every } A \in \mathcal{M} \text{ and every } x \in A.$$

## Depends on

- [Block–Marschak polynomials and random utility](block-marschak-polynomials-and-random-utility.md)

## Expansion

- Necessity: by Möbius inversion on the lattice of supersets of $A$, $q(x, A)$ is the probability that the alternatives ranked above $x$ are exactly $X \setminus A$, hence nonnegative.
- Flow identities: show that for every menu $A \ne X$ the numbers $q(x, A)$ satisfy $\sum_{x \in A} q(x, A) = \sum_{y \in X \setminus A} q(y, A \cup \{y\})$, so that they define a nonnegative unit flow from $X$ to $\emptyset$ on the lattice of subsets of $X$ ordered by removing one element.
- Sufficiency: decompose this flow into paths, each of which is a ranking of $X$, and check that the induced distribution on rankings reproduces $p$.

## Sources

- H. D. Block and J. Marschak, *Random orderings and stochastic theories of responses*, in I. Olkin et al. (eds.), *Contributions to Probability and Statistics*, Stanford University Press, 1960, pp. 97–132 (necessity of the conditions) (not read; unverified).
- Jean-Claude Falmagne, *A representation theorem for finite random scale systems*, *Journal of Mathematical Psychology* 18(1):52–72, 1978, [doi:10.1016/0022-2496(78)90048-2](https://doi.org/10.1016/0022-2496(78)90048-2), Theorem 4 (sufficiency for every finite $X$), as cited in McFadden 2003, proof of Theorem 3.3 (not read; unverified).
- Daniel L. McFadden, *Revealed stochastic preference: a synthesis*, working paper, University of California, Berkeley, 2003; published in *Economic Theory*, 2005, [doi:10.1007/s00199-004-0495-3](https://doi.org/10.1007/s00199-004-0495-3), Section 3, Theorem 3.3 (equivalence of a rationalizing distribution over rankings, condition (a), with nonnegative Block–Marschak polynomials, condition (f), when the menus form a net) and Remark 3.4 (the exhaustive case is due to Falmagne 1978).
- Christopher P. Chambers, Yusufcan Masatlioglu, and Christopher Turansick, *Correlated choice*, *Theoretical Economics* 19:1087–1117, 2024, [doi:10.3982/TE5184](https://doi.org/10.3982/TE5184), footnote 4, p. 1090 (nonnegativity of the Block–Marschak polynomials is the standard random utility axiom) and Appendix B.1, proof of Lemma 1, p. 1104 (by Falmagne 1978, nonnegative Block–Marschak polynomials suffice for a random utility representation).
