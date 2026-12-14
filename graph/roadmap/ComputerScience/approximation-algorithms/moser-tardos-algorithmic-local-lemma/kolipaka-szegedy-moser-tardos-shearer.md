# Kolipaka–Szegedy: Moser–Tardos under Shearer's condition

Kolipaka and Szegedy show that the Moser–Tardos resampling algorithm succeeds under Shearer's optimal condition on the event probabilities, the exact limit of the Lovász local lemma for a given dependency graph, with the expected number of resamplings bounded by ratios of Shearer's polynomials.

**Theorem (Kolipaka and Szegedy, 2011).** Let $\mathcal{V}$ be a finite set of mutually independent random variables and $A_1, \dots, A_m$ events, each determined by the variables in a set $\mathrm{vbl}(A_i) \subseteq \mathcal{V}$; let $G$ be the dependency graph on $\{1, \dots, m\}$ with $i \sim j$ when $i \ne j$ and $\mathrm{vbl}(A_i) \cap \mathrm{vbl}(A_j) \ne \emptyset$, and put $p_i = \Pr[A_i] \in [0, 1]$. For an independent set $S$ of $G$ let

$$
q_S(G, p) = \sum_{T} (-1)^{|T \setminus S|} \prod_{j \in T} p_j ,
$$

the sum over all independent sets $T$ of $G$ with $T \supseteq S$ (so $q_\emptyset(G, p)$ is the independence polynomial of $G$ evaluated at $-p$). Suppose $p$ lies in Shearer's region: $q_\emptyset(G, p') > 0$ for every $p' \in [0,1]^m$ with $p' \le p$ coordinatewise; then $q_S(G, p) \ge 0$ for every independent set $S$. Consider the Moser–Tardos algorithm: sample all variables independently; while some event occurs, choose an occurring event by a rule that depends only on the history of the algorithm so far (not on future samples) and replace the values of its variables by fresh independent samples. Then for every such rule, each event $A_i$ is resampled an expected number of times at most $q_{\{i\}}(G, p)/q_\emptyset(G, p)$ (which is $0$ when $p_i = 0$). In particular the algorithm terminates with probability $1$, after an expected total of at most $\sum_{i=1}^m q_{\{i\}}(G, p)/q_\emptyset(G, p)$ resamplings, with an assignment under which no $A_i$ occurs.

## Expansion

The analysis refines Moser and Tardos's witness trees. Each resampling step has a witness tree, and the probability that a given proper witness tree occurs is at most the product of the probabilities of its labels. Kolipaka and Szegedy group witness trees by their layers and pass to *stable set sequences*: sequences $(I_1, \dots, I_k)$ of nonempty independent sets of $G$ in which every element of $I_{j+1}$ is equal or adjacent to some element of $I_j$. The expected number of resamplings of $A_i$ is bounded by the total weight $\sum \prod_j \prod_{v \in I_j} p_v$ of stable set sequences with $I_1 = \{i\}$.

The second half is algebraic: by a transfer-matrix (inclusion–exclusion) argument the generating sum of stable set sequences starting with $\{i\}$ equals $q_{\{i\}}(G, p)/q_\emptyset(G, p)$ when $p$ is in Shearer's region, and in particular converges there. This is the same quantity that appears in Shearer's proof that his condition is the exact range of validity of the local lemma for the graph $G$.

Key unstated prerequisites needed before this node is ready for formalization:

- The Moser–Tardos algorithm in the variable model and the witness-tree lemma bounding the probability of a witness tree by the product of its label probabilities.
- Stable set sequences and the injection from witness trees with root label $i$ into stable set sequences starting with $\{i\}$.
- Shearer's polynomials $q_S(G, p)$, their relation to the multivariate independence polynomial at $-p$, and Shearer's region.
- The identity between the weighted count of stable set sequences starting with $\{i\}$ and $q_{\{i\}}/q_\emptyset$ inside Shearer's region.

## Depends on

- [Moser-Tardos resampling algorithm in the variable model](moser-tardos-algorithm.md)
- [Evaluating the independence polynomial](../../../GraphTheory/independence-and-domination/independence-polynomial-of-claw-free-graphs/aeval-independence-poly.md)

## Proof depends on

- [Moser-Tardos resampling algorithm in the variable model](moser-tardos-algorithm.md)
- [Moser-Tardos witness tree lemma](moser-tardos-witness-tree-lemma.md)
- [Evaluating the independence polynomial](../../../GraphTheory/independence-and-domination/independence-polynomial-of-claw-free-graphs/aeval-independence-poly.md)

## Sources

- K. Kolipaka and M. Szegedy, "Moser and Tardos meet Lovász", Proceedings of the Forty-Third Annual ACM Symposium on Theory of Computing (STOC 2011), 235–244, [https://doi.org/10.1145/1993636.1993669](https://doi.org/10.1145/1993636.1993669) (main theorem: termination of the Moser–Tardos algorithm under Shearer's condition with the stated bound on expected resamplings, stated in Section 1; stable set sequences in the body).
