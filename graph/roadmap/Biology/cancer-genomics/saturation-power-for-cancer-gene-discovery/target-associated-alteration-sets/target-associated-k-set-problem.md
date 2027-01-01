# Target associated k-set problem

**Problem.** Let $J = \{j_1, \dots, j_m\}$ be tumour samples and $G = \{g_1, \dots, g_n\}$ genes, with $A_g \subseteq J$ the samples in which gene $g$ is altered. Each sample has a target value $w_j \in \mathbb{R}$ (a normalized functional phenotype) and a penalty $p_j > 0$ with $p_j \ge -w_j$, as the source's penalty convention gives. For $S \subseteq G$ let $c_S(j) = |\{g \in S : j \in A_g\}|$ and $U_S = \bigcup_{g \in S} A_g$. The weight of $S$ is

$$W(S) = \sum_{j \in U_S} w_j - \sum_{j \in U_S} \big(c_S(j) - 1\big)\, p_j ,$$

rewarding coverage of high-target samples and penalizing samples covered more than once; $W(\varnothing) = 0$. The **target associated $k$-set problem** asks for a set $S$ with $|S| \le k$ such that $W(T) \le W(S)$ for every $T \subseteq G$ with $|T| \le k$, that is, for an $S$ with $|S| \le k$ maximizing $W(S)$. Such a set is an optimal $k$-set. The definitions of $W$ and of an optimal $k$-set make sense for arbitrary real $w_j$ and $p_j$; the assumptions $p_j > 0$ and $p_j \ge -w_j$ are those of the source's problem. When the set of genes is finite, an optimal $k$-set exists for every $k$ ([Exists is Optimal KSet](../exists-is-optimal-kset.md)).

Its further properties have pages of their own: [the weight as coverage minus penalties](../target-weight-eq-coverage-sub.md), [the unit-weight case](../target-weight-unit.md), [the gain of the greedy stage](../target-weight-insert-sub-eq-reset.md), [the $1/k$ guarantee of the greedy algorithm for $k > 0$](../greedy-run-approximation.md) and [its tightness](../exists-tight-greedy-run.md).

## Expansion

With $w_j = p_j = 1$, $W(S) = |U_S| - \sum_{g \in S} |A_g| + |U_S|$ is the objective of the maximum weight submatrix problem, coverage minus overlap. That problem takes the best set of exactly $k$ genes, this one the best set of at most $k$, and the two optima can differ: for three genes altered in the same single sample and $k = 3$ they are $-1$ and $1$. The greedy stage weight is exactly the marginal gain of $W$, since after the reset a previously covered sample contributes $-p_j$, the penalty for covering it again; for $k > 0$ the best positive first pick, or the empty set when no gain is positive, is worth at least $W(S^*)/k$ because $W(S^*) \le \sum_{g \in S^*} \sum_{j \in A_g} w_j$ and later stages never decrease $W$, giving the $1/k$ guarantee. The planted-model result is a concentration argument: with enough samples, the empirical weights of planted genes exceed those of independently altered genes, uniformly over the $n$ genes and $k$ stages. Significance is assessed by permuting target values across samples while keeping the alteration sets fixed.

## Remarks

The source's claims beyond the statement above. The problem is NP-hard (Theorem 1, Section "Computational problem"; its proof identifies the problem at unit weights with the maximum weight submatrix problem and doesn't treat the difference noted above). For a planted model, the greedy algorithm recovers the planted set: in the model a set $H$ of $k$ genes has mutually exclusive alterations associated with the target, every other gene $g$ is altered in each sample with a probability $p_g$, independently of everything else, and the targets satisfy $\sum_j w_j = 0$ and $|w_j| \le 1$; the source lists two further assumptions on the weights of $H$ in the same place. Given $m \in \Omega(k^2 \ln(n/\delta))$ samples from the model, the greedy algorithm returns $H$ with probability $\ge \delta$, as printed (Proposition 3, Section "Greedy algorithm").

## Sources

- R. Sarto Basso, D. S. Hochbaum, F. Vandin, "Efficient algorithms to discover alterations with complementary functional association in cancer", PLoS Computational Biology 15 (2019) e1006802, Theorem 1, Propositions 1–3, Algorithm 1, <https://doi.org/10.1371/journal.pcbi.1006802> (PMC6550413).
