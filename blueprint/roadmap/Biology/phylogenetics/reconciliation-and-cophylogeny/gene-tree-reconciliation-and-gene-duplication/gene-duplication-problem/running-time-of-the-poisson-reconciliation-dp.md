# Running time of the Poisson reconciliation DP

This page gives the running time of the dynamic program that computes the maximum likelihood of reconciling a gene tree with a species tree whose branches carry lengths. In this model, the duplications on each branch are Poisson counts.

**Trees.** A gene tree is a rooted binary tree whose leaves are labelled by species names, possibly with repeats. Every internal node of a binary tree has exactly two children. A species tree is a gene tree whose leaves carry pairwise distinct labels. Let $S$ be a species tree whose node $s$ carries the length $|s|$ of the branch ending at $s$. Let $G$ be a gene tree whose leaf labels all occur among the leaf labels of $S$. For a tree $T$, $T(v)$ is the subtree rooted at node $v$ and $|T|$ is its number of nodes. We write $x \le y$ when $y$ lies on the path from the root to $x$. The **LCA mapping** $m^*$ sends each node $g$ of $G$ to the least common ancestor in $S$ of the leaves of $S$ labelled by the leaves of $G(g)$.

**Reconciliations.** A node $g$ of $G$ is an **lca-speciation** if its two children are not mapped to $m^*(g)$. A **reconciliation** is a pair $R = \langle m, \Sigma\rangle$. Here $m : V(G) \to V(S)$ sends each leaf of $G$ to its species and respects ancestry: $m(u) \le m(v)$ whenever $u \le v$, and $m^*(g) \le m(g)$ for every $g$. $\Sigma$ is a set of lca-speciations with $m(g) = m^*(g)$ for $g \in \Sigma$. The elements of $\Sigma$ are the speciations of $R$, and every other internal node is a duplication. Let $\mathrm{spec}_{R^*}(s)$ be the number of lca-speciations $g$ with $m^*(g) = s$.

**Likelihood.** With a constant duplication rate $\lambda$, the number of duplications on a branch of length $\tau$ is Poisson, $P(\tau, d \mid \lambda) = e^{-\lambda\tau}(\lambda\tau)^d / d!$.

**Dynamic program.** Let $\varphi(m^*, s)$ be the number of internal nodes $g$ of $G$ with $m^*(g) \le s$. Let $s$ be an internal node with children $s_1, s_2$. A triplet $\langle \sigma, \kappa_1, \kappa_2\rangle$ is **acceptable** for $s$ if some reconciliation $\langle m, \Sigma\rangle$ has exactly $\sigma$ speciations mapped to $s$ and exactly $\kappa_k$ internal nodes of $G$ mapped into $S(s_k)$, for $k = 1, 2$. $\mathrm{Acc}(s, s_1, s_2)$ is the set of acceptable triplets. Let $p(s, \delta) = P(|s|, \delta \mid \lambda)$. Define $M(s, \kappa)$ for $s \in S$ and $\kappa = 0, \dots, \varphi(m^*, s)$, where $\kappa$ is the number of duplication and speciation nodes placed in the subtree $S(s)$. Set $M(s,\kappa) = -\infty$ for any other $\kappa$. At a leaf, $M(s,\kappa) = P(|s|, \kappa \mid \lambda)$. At an internal node with exactly two children $s_1, s_2$, $M(s, \kappa)$ is the maximum of $p(s,\delta)\, M(s_1, \kappa_1)\, M(s_2, \kappa_2)$. The maximum runs over $\delta = 0, \dots, \kappa$ duplications on the branch ending at $s$, $\sigma = 0, \dots, \mathrm{spec}_{R^*}(s)$ speciations mapped to $s$, and splits $\kappa = \kappa_1 + \kappa_2 + \sigma + \delta$ with $\langle \sigma, \kappa_1, \kappa_2\rangle \in \mathrm{Acc}(s, s_1, s_2)$. The table is the set of all values $M(s, \kappa)$.

**Acceptability queries.** An acceptability query asks whether a triplet lies in $\mathrm{Acc}(s, s_1, s_2)$. With caching, each answer is computed once and stored, so later lookups reuse it.

**Theorem.** With cached acceptability queries the table costs $O(|S|\,|G|^4)$ time.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)
- [Poisson law as a probability measure](../../../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)

## Proof depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Sources

- P. Górecki, G. J. Burleigh, O. Eulenstein, "Maximum likelihood models and algorithms for gene tree evolution with duplications and losses", BMC Bioinformatics 12 (Suppl 1): S15 (2011), Section 'Acceptable configuration' (complexity analysis after Lemma 2), <https://doi.org/10.1186/1471-2105-12-s1-s15>, PMCID PMC3044269.
