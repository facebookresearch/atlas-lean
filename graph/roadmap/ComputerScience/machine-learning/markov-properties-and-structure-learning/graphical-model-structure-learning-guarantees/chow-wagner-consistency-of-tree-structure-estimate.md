# Chow-Wagner consistency of the maximum-likelihood tree structure estimate

If i.i.d. samples with finite alphabets come from a tree-structured law with a unique maximum-mutual-information spanning tree, the Chow–Liu tree computed from empirical mutual informations equals the true tree for all large sample sizes almost surely.

**Theorem (Chow–Wagner).** Let $X^{(1)},X^{(2)},\dots$ be i.i.d. random vectors with values in $\prod_{v\in V}\mathcal X_v$, $V$ finite with $|V|\ge2$, $\mathcal X_v$ finite, with law $P$ that is Markov to a spanning tree $T$ of the complete graph on $V$, such that $T$ is the unique maximum-weight spanning tree for the weights $I_P(X_u;X_v)$. Let $\hat P_n$ be the empirical law and $\hat T_n$ a maximum-weight spanning tree for the weights $I_{\hat P_n}(X_u;X_v)$. Then almost surely $\hat T_n=T$ for all sufficiently large $n$. Root $\hat T_n$ at a fixed vertex $r$ and define the Chow–Liu estimate

$$
\hat P^{\hat T_n}_n(x)=\hat P_n(x_r)\prod_{(u\to v)\in\hat T_n}\hat P_n(x_v\mid x_u),
$$

where $\hat P_n(x_v\mid x_u)=\hat P_n(x_u,x_v)/\hat P_n(x_u)$ when $\hat P_n(x_u)>0$ and is an arbitrary fixed probability vector in $x_v$ otherwise (such $x$ then have estimate $0$). Then $\hat P^{\hat T_n}_n\to P$ almost surely.

## Expansion

Empirical mutual informations converge almost surely to the true ones by the strong law and continuity of mutual information on a finite alphabet, and uniqueness of the maximum spanning tree gives a positive gap, so the greedy tree is eventually correct; the rooted product of empirical conditionals then converges to $P$, which is Markov to $T$. A good expansion adds pages for empirical mutual information, continuity of mutual information, stability of maximum spanning trees under small weight perturbations, and the rooted tree factorization.

## Depends on

- [Chow–Liu optimality](../../../../InformationTheory/entropy-and-mutual-information/chow-liu-trees/divergence-le-divergence-iff.md)

## Proof depends on

- [Chow–Liu optimality](../../../../InformationTheory/entropy-and-mutual-information/chow-liu-trees/divergence-le-divergence-iff.md)
- [Kruskal's algorithm gives a minimum spanning forest](../../../graph-algorithms/spanning-trees-flows-matchings/kruskal-s-algorithm/kruskal-minimal.md)

## Sources

- C. K. Chow, T. J. Wagner, *Consistency of an estimate of tree-dependent probability distributions*, IEEE Transactions on Information Theory 19(3):369-371, 1973. Main theorem. <https://doi.org/10.1109/TIT.1973.1055013>
