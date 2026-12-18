# Induced subgraph counts in graphs satisfying a regularity instance

Let $R$ be a regularity instance of order $\ell$ with densities $\eta_{i,j}$, viewed as the weighted complete graph on $\{1, \dots, \ell\}$ with these weights. For a graph $H$ on $h \le \ell$ vertices put

$$
\mathrm{IC}(H, R) = \binom{\ell}{h}^{-1} \sum_{S} \mathrm{IC}(H, R_S),
$$

where $S$ runs over the $h$-element subsets of $\{1, \dots, \ell\}$, $R_S$ is the weighted complete graph on $S$ with the weights $\eta_{i,j}$, and $\mathrm{IC}(H, R_S)$ is the quantity of the linked induced counting lemma (with $S$ in place of $\{1, \dots, h\}$), so that $\mathrm{IC}(H, R)$ is the average of $\mathrm{IC}(H, R_S)$ over the $h$-sets $S$.

This node covers the following estimate. For every $\delta > 0$ and every integer $q \ge 1$ there are an integer $k = k(\delta, q)$, a real $\gamma = \gamma(\delta, q) > 0$ and a lower bound $m_0$ on the class sizes with the following property. Let $R$ be a regularity instance of order $\ell \ge k$ and error parameter at most $\gamma$, let $\mathcal A$ be a set of pairwise non-isomorphic graphs on $q$ vertices, and let $G$ be a graph on $n$ vertices that satisfies $R$, with $n$ divisible by $\ell$ and $n/\ell \ge m_0$. Then the number of $q$-element vertex sets of $G$ that induce a graph isomorphic to a member of $\mathcal A$ is within $\delta \binom{n}{q}$ of

$$
\Big( \sum_{H \in \mathcal A} \mathrm{IC}(H, R) \Big) \binom{n}{q}.
$$

For a single graph $H$ the source proves the same estimate for every $h \le q$ (with $h$ in place of $q$ in the binomial coefficient); for $\mathcal A$ empty both sides are $0$.

## Expansion

The source states its Lemma 4.8 and Corollary 4.9 for every graph that satisfies the instance, with no lower bound on the class sizes, while its densities follow the floor convention of Comment 2.5 and its instances allow designated exceptional pairs. The lower bound $m_0$ above is this page's addition. Expanding this node means fixing $m_0$, in terms of $\delta$, $q$ and, if needed, $\ell$, with a proof that accounts for the rounding of the densities, for the exceptional pairs and, if the divisibility condition is dropped, for classes of unequal size, and checking the proof that testable properties are regular-reducible, on its own page in this folder, against the estimate so stated.

## Proof sketch

Sample $h$ vertices of $G$. Since the order of $R$ is large, with probability at least $1 - \delta/3$ they lie in distinct classes of the equipartition (a birthday estimate); since few pairs are irregular and $\gamma$ is small, with probability at least $1 - \delta/3$ all the pairs of classes they meet are $\gamma$-regular. Conditioned on the classes they meet, the induced counting lemma gives the probability of an induced copy of $H$ up to $\delta/3$. Summing the single-graph estimate, with $\delta$ divided by the at most $2^{\binom{q}{2}}$ graphs on $q$ vertices, gives the estimate for $\mathcal A$.

## Depends on

- [Regularity instances](regularity-instance.md): the instance and its densities.
- [Induced counting lemma for regular tuples of vertex sets](induced-counting-lemma-for-regular-tuples.md): the quantity $\mathrm{IC}(H, W)$.

## Proof depends on

- [Induced counting lemma for regular tuples of vertex sets](induced-counting-lemma-for-regular-tuples.md): the count inside the classes met by the sample.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Definition 4.7, Lemma 4.8 and its proof (the single-graph estimate), and Corollary 4.9 and its proof (the statement for a family) in Section 4. The source's Definition 4.7 writes the sum without the factor $\binom{\ell}{h}^{-1}$; its proof of Lemma 4.8 computes the probability that a random set of $h$ vertices induces $H$ as the average of $\mathrm{IC}(H, W)$ over the $h$-sets $W$ of classes, and its proof of Lemma 4.1 compares $\sum_{H \in \mathcal A} \mathrm{IC}(H, R)$ with $1/2$, so this page states the average. The divisibility of $n$ is the source's standing assumption (Section 2.3, last paragraph), which its proof uses through classes of equal size. Reading the family as pairwise non-isomorphic graphs, and the case of an empty family, are this page's.
