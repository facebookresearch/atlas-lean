# Enhancing regularity with few edge modifications

For all reals $\delta, \gamma$ with $0 < \delta \le \gamma \le 1$ and every $\eta \in [0, 1]$ there is an integer $m_0 = m_0(\eta, \delta, \gamma)$ with the following property. Let $A$ and $B$ be disjoint vertex sets of a finite simple graph with $|A| = |B| = m \ge m_0$, such that $(A, B)$ is a $(\gamma + \delta)$-regular pair with $|d(A, B) - \eta| \le \delta$. Then changing the adjacency of at most $50 \delta m^2 / \gamma^2$ pairs $\{a, b\}$ with $a \in A$ and $b \in B$ turns $(A, B)$ into a $\gamma$-regular pair of density exactly $\eta$, that is, with exactly $\lfloor \eta m^2 \rfloor$ edges between $A$ and $B$.

## Proof sketch

The source proves it in two steps.

1. (Lemma 3.2.) If $(A, B)$ is $(\gamma + \delta)$-regular with density within $\delta$ of $\eta$, then at most $2 \delta m^2$ changes make the density exactly $\eta$ and keep the pair $(\gamma + 2\delta)$-regular: delete (or add) each edge (or non-edge) independently with a suitable probability, then correct the edge count deterministically. Hoeffding's inequality and a union bound over the at most $2^{2m}$ pairs of subsets control the densities of all large subpairs at once.
2. (Lemma 3.3.) If $(A, B)$ has density exactly $\eta$ and every pair of subsets of size $\gamma m$ has density within $\gamma + \delta$ of $\eta$, then at most $3 \delta m^2 / \gamma$ changes make it $\gamma$-regular with density exactly $\eta$: resample each pair independently with probability $2\delta/(\delta + \gamma)$ as an edge of probability $\eta$, which pulls the density of every large subpair towards $\eta$, then correct the edge count.

Step 1, a regularity estimate in the passage from subsets of size $(\gamma + 2\delta)m$ to subsets of size $\gamma m$, and step 2 with $14\delta/\gamma$ in place of $\delta$ give at most $2\delta m^2 + 42 \delta m^2/\gamma^2 \le 50 \delta m^2/\gamma^2$ changes.

## Depends on

- [Regular pairs and regular equipartitions](regular-pairs-and-regular-equipartitions.md): $\gamma$-regular pairs and densities.

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md): the source's Chernoff-type bound (its Lemma 3.4) for independent $\{0, 1\}$-valued variables, the case of variables in $[0, 1]$.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Section 3, Lemma 3.1 (the statement), Lemmas 3.2 and 3.3 and their proofs (the two steps), Lemma 3.4 (the large deviation bound) and the proof of Lemma 3.1 (the final count). Densities are read with the floor convention of Comment 2.5. The source writes the size threshold as a function of $\eta$ and $\delta$ only, while its proof also uses the thresholds of Lemmas 3.2 and 3.3, written with $\delta$ and $\gamma$; letting $m_0$ depend on all three, and naming the changed pairs as pairs between $A$ and $B$ (the only pairs the proof changes), are this page's readings.
