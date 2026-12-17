# Positive set betweenness characterizes no-uncertainty temptation representations

*Setting.* Let $B$ be a finite nonempty set of prizes, $\Delta(B)$ the set of lotteries on $B$, and $\succsim$ a preference on the set of closed nonempty subsets of $\Delta(B)$ (menus).

- A *finite additive EU representation* is a pair of finite families $w_1, \dots, w_I$ and $v_1, \dots, v_J$ of expected-utility functions on $\Delta(B)$ such that

    $$V(x) = \sum_{i=1}^{I} \max_{\beta \in x} w_i(\beta) - \sum_{j=1}^{J} \max_{\beta \in x} v_j(\beta)$$

    represents $\succsim$.

- A *no-uncertainty representation* is a function representing $\succsim$ of the form

    $$V_{NU}(x) = \max_{\beta \in x} \Big[u(\beta) + \sum_{j=1}^{J} v_j(\beta)\Big] - \sum_{j=1}^{J} \max_{\beta \in x} v_j(\beta),$$

    with $u$ and $v_1, \dots, v_J$ expected-utility functions. Equivalently, $V_{NU}(x) = \max_{\beta \in x}[u(\beta) - c(\beta, x)]$ with

    $$c(\beta, x) = \sum_j \max_{\beta' \in x} v_j(\beta') - \sum_j v_j(\beta).$$

- *Positive set betweenness:* $x \succsim y$ implies $x \succsim x \cup y$.

**Theorem.** $\succsim$ has a no-uncertainty representation if and only if it has a finite additive EU representation and satisfies positive set betweenness.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [One positive state if and only if positive set betweenness](one-positive-state-iff-positive-set-betweenness.md)

The remaining step is the change of variables $u = w_1 - \sum_j v_j$, which turns a finite additive EU representation with one positive state into a no-uncertainty representation and back.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Section 5 (no-uncertainty representation $V_{NU}$, Axiom 5, Lemma 1, Theorem 3). The source derives Theorem 3 from Lemma 1 by the change of variables it describes before the theorem. The source writes its preference relation on menus as $\succ$ with weak part $\succeq$; the page writes $\succsim$.
