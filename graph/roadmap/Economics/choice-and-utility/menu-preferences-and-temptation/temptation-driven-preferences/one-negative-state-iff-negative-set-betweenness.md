# One negative state if and only if negative set betweenness

*Setting.* Let $B$ be a finite nonempty set of prizes, $\Delta(B)$ the set of lotteries on $B$, and $\succsim$ a preference on the set of closed nonempty subsets of $\Delta(B)$ (menus). A *finite additive EU representation* of $\succsim$ is a pair of finite families $w_1, \dots, w_I$ and $v_1, \dots, v_J$ of expected-utility functions on $\Delta(B)$ such that

$$V(x) = \sum_{i=1}^{I} \max_{\beta \in x} w_i(\beta) - \sum_{j=1}^{J} \max_{\beta \in x} v_j(\beta)$$

represents $\succsim$; the $v_j$ are its *negative states*. The preference satisfies *negative set betweenness* if $x \succsim y$ implies $x \cup y \succsim y$.

**Lemma.** Suppose $\succsim$ has a finite additive EU representation. Then it has a finite additive EU representation with exactly one negative state ($J = 1$) if and only if it satisfies negative set betweenness.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [One positive state if and only if positive set betweenness](one-positive-state-iff-positive-set-betweenness.md)


## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Section 5 (Axiom 6, Lemma 2). The source writes its preference relation on menus as $\succ$ with weak part $\succeq$; the page writes $\succsim$.
