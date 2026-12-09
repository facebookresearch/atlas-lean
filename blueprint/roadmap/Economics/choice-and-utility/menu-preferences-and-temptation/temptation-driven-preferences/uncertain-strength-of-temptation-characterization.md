# Desire for commitment and negative set betweenness characterize uncertain strength of temptation

*Setting.* Let $B$ be a finite nonempty set of prizes, $\Delta(B)$ the set of lotteries on $B$, and $\succsim$ a preference on the set of closed nonempty subsets of $\Delta(B)$ (menus).

- A *finite additive EU representation* is a pair of finite families $w_1, \dots, w_I$ and $v_1, \dots, v_J$ of expected-utility functions on $\Delta(B)$ such that

    $$V(x) = \sum_{i=1}^{I} \max_{\beta \in x} w_i(\beta) - \sum_{j=1}^{J} \max_{\beta \in x} v_j(\beta)$$

    represents $\succsim$.

- An *uncertain strength of temptation representation* is a function representing $\succsim$ of the form

    $$V_{US}(x) = \sum_{i=1}^{I} q_i \max_{\beta \in x} \big[u(\beta) - \gamma_i\, c(\beta, x)\big], \qquad c(\beta, x) = \max_{\beta' \in x} v(\beta') - v(\beta),$$

    with $I \ge 1$, $q_i > 0$, $\sum_i q_i = 1$, $\gamma_i \ge 0$, and $u$, $v$ expected-utility functions.

- *Desire for commitment:* every menu $x$ contains some $\alpha$ with $\{\alpha\} \succsim x$.
- *Negative set betweenness:* $x \succsim y$ implies $x \cup y \succsim y$.

**Theorem.** $\succsim$ has an uncertain strength of temptation representation if and only if it has a finite additive EU representation and satisfies desire for commitment and negative set betweenness.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [One negative state if and only if negative set betweenness](one-negative-state-iff-negative-set-betweenness.md)
- [Desire for commitment decomposes the positive states](desire-for-commitment-decomposes-positive-states.md)

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>.
    - Locations: Section 5 (representation $V_{US}$, Axiom 6, Theorem 4) and Appendix G (proof of Theorem 4).
    - For sufficiency, the source combines Lemma 2 and Lemma 6 into

        $$V(x) = \sum_i \max_{\beta \in x}[a_i u(\beta) + b_i v(\beta)] - \max_{\beta \in x} v(\beta)$$

        with $a_i, b_i \ge 0$ and $\sum_i a_i = \sum_i b_i = 1$. It then removes every $i$ with $a_i = 0$ by rescaling $v$, and sets $q_i = a_i$, $\gamma_i = b_i / a_i$. If some $i$ with $a_i = 0$ has $b_i = 1$, then every other $b_k = 0$, and $V(x) = \max_{\beta \in x} u(\beta)$: an uncertain strength of temptation representation with $I = 1$ and $\gamma_1 = 0$ (Appendix G).

    - The source writes its preference relation on menus as $\succ$ with weak part $\succeq$; the page writes $\succsim$.
