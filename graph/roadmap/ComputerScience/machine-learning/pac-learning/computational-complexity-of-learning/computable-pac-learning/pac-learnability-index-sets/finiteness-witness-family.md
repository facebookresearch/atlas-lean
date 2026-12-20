# The hypothesis family indexed by c.e. set sizes

Fix an effective listing $(h_i)_{i\in\mathbb N}$ of all eventually constant functions $\mathbb N\to\{0,1\}$: beyond some input each $h_i$ has a single label, which may be $0$ or $1$. Let $W_j$ be the domain of program $j$ in the standard numbering of partial computable functions, with $W_{j,s}$ its finite stage-$s$ approximation in the standard increasing enumeration. The **cardinality-cutoff family** consists of the classes

$$
\mathcal H_j=\{h_i : i\in\mathbb N,\ \exists s\in\mathbb N,\ i\le |W_{j,s}|\},\qquad j\in\mathbb N.
$$

This is a uniform enumeration: at stage $s$ the eligible indices are $0,\ldots,|W_{j,s}|$. In particular the index $0$ is eligible even when $W_j$ is empty.

## Depends on

- [Computable families of binary hypothesis classes](computable-family.md)
- [Enumeration of a predicate](../../../../../../TheoryOfComputation/computability/enumerators/enumerates.md)

## Proof depends on

None.

## Sources

- Tom F. Sterkenburg, [“On characterizations of learnability with computable learners”](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.3, Example 2 (the class denoted by $H_{\mathrm{fin}}$), and §4.2, proof of Proposition 13 (the sets $N_j$).
