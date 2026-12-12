# Target associated k-set problem

**Problem.** Let $J = \{j_1, \dots, j_m\}$ be tumour samples and $G = \{g_1, \dots, g_n\}$ genes, with $A_g \subseteq J$ the samples in which gene $g$ is altered. Each sample has a target value $w_j \in \mathbb{R}$ (a normalized functional phenotype) and a penalty $p_j > 0$ with $p_j \ge -w_j$, as the source's penalty convention gives. For $S \subseteq G$ let $c_S(j) = |\{g \in S : j \in A_g\}|$ and $U_S = \bigcup_{g \in S} A_g$. The weight of $S$ is

$$W(S) = \sum_{j \in U_S} w_j - \sum_{j \in U_S} \big(c_S(j) - 1\big)\, p_j ,$$

rewarding coverage of high-target samples and penalizing samples covered more than once; $W(\varnothing) = 0$. The **target associated $k$-set problem** asks for a set $S$ with $|S| \le k$ such that $W(T) \le W(S)$ for every $T \subseteq G$ with $|T| \le k$, that is, for an $S$ with $|S| \le k$ maximizing $W(S)$. Such a set is an optimal $k$-set. The definitions of $W$ and of an optimal $k$-set make sense for arbitrary real $w_j$ and $p_j$; the assumptions $p_j > 0$ and $p_j \ge -w_j$ are those of the source's problem. When the set of genes is finite, an optimal $k$-set exists for every $k$ ([Exists is Optimal KSet](../exists-is-optimal-kset.md)).

Its further properties have pages of their own: [the weight as coverage minus penalties](../target-weight-eq-coverage-sub.md), [the unit-weight case](../target-weight-unit.md), [the gain of the greedy stage](../target-weight-insert-sub-eq-reset.md), [the $1/k$ guarantee of the greedy algorithm](../greedy-run-approximation.md) and [its tightness](../exists-tight-greedy-run.md).

## Expansion

NP-hardness follows by reduction from the maximum weight submatrix problem: with $w_j = p_j = 1$, $W(S) = |U_S| - \sum_{g \in S} |A_g| + |U_S|$ coincides with that problem's objective of coverage minus overlap. The greedy stage weight is exactly the marginal gain of $W$, since after the reset a previously covered sample contributes $-p_j$, the penalty for covering it again; the first greedy pick alone is worth at least $W(S^*)/k$ because $W(S^*) \le \sum_{g \in S^*} \sum_{j \in A_g} w_j$ and later stages never decrease $W$, giving the $1/k$ guarantee. Significance is assessed by permuting target values across samples while keeping the alteration sets fixed.

## Remarks

The source's claims beyond the statement above. On hardness: "Theorem 1. The Target Associated k-Set problem is NP-hard." (Section "Computational problem".) On a planted model, in which a set $H$ of $k$ genes has mutually exclusive alterations associated with the target and the other genes are altered independently: "Proposition 3. If $m \in \Omega(k^2 \ln(n/\delta))$ samples from the generative model above are provided to the greedy algorithm, then the solution of the greedy algorithm is $H$ with probability $\ge \delta$." (Section "Greedy algorithm", as printed; the generative model and its assumptions are stated in the same section.)

## Sources

- R. Sarto Basso, D. S. Hochbaum, F. Vandin, "Efficient algorithms to discover alterations with complementary functional association in cancer", PLoS Computational Biology 15 (2019) e1006802, Theorem 1, Propositions 1–3, Algorithm 1, <https://doi.org/10.1371/journal.pcbi.1006802> (PMC6550413).
