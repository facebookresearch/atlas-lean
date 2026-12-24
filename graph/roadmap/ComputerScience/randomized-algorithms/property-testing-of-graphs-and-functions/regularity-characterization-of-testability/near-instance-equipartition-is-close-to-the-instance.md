# An equipartition close to a regularity instance gives closeness to satisfying it

Let $R$ be a regularity instance with error parameter $\gamma$, order $k$, densities $\eta_{i,j}$ and exceptional set $\bar R$, and let $0 < \varepsilon \le 1$. Put $\beta = \gamma^2 \varepsilon / 50$. Let $G$ be a graph whose number $n$ of vertices is divisible by $k$, with $n/k$ at least the threshold $m_0(\eta_{i,j}, \beta, \gamma)$ of the linked lemma on enhancing regularity for every pair $(i, j) \notin \bar R$. Suppose that $G$ has an equipartition $\{V_1, \dots, V_k\}$ such that

1. $|d(V_i, V_j) - \eta_{i,j}| \le \beta$ for all $1 \le i < j \le k$;
2. $(V_i, V_j)$ is $(\gamma + \beta)$-regular for every $(i, j) \notin \bar R$.

Then $G$ is $\varepsilon$-close to satisfying $R$: changing at most $\varepsilon n^2$ vertex pairs turns $G$ into a graph that satisfies $R$ with the same equipartition. For $k = 1$ the hypotheses are empty and no change is needed.

## Proof sketch

For each $(i, j) \notin \bar R$, apply the lemma on enhancing regularity with $\delta = \beta$, which satisfies $\delta \le \gamma$, to $(V_i, V_j)$: at most $50 \beta (n/k)^2/\gamma^2 = \varepsilon n^2/k^2$ changes between $V_i$ and $V_j$ make the pair $\gamma$-regular of density exactly $\eta_{i,j}$. The changes for different pairs touch disjoint sets of vertex pairs, and there are fewer than $k^2$ pairs, so at most $\varepsilon n^2$ changes are made in total.

## Depends on

- [Regularity instances](regularity-instance.md): the instance and closeness to satisfying it.
- [Enhancing regularity with few edge modifications](enhancing-regularity-with-few-edge-modifications.md): the size threshold $m_0$ in the hypothesis.

## Proof depends on

- [Enhancing regularity with few edge modifications](enhancing-regularity-with-few-edge-modifications.md): applied to each pair outside $\bar R$.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Corollary 3.8 and its proof, at the end of Section 3. The source states the corollary without the divisibility and size conditions: it assumes throughout that the number of vertices is divisible by the small integers involved (Section 2.3, last paragraph), and its proof applies Lemma 3.1 to pairs of size $n/k$, which needs them. Stating them, the bound $\varepsilon \le 1$ (which gives $\delta \le \gamma$), and the case $k = 1$ are this page's additions.
