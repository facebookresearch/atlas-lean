# Desire for commitment characterizes weak temptation representations

*Setting.* Let $B$ be a finite nonempty set of prizes, $\Delta(B)$ the set of lotteries on $B$, and $\succsim$ a preference on the set of closed nonempty subsets of $\Delta(B)$ (menus). A function $U : \Delta(B) \to \mathbb R$ is an *expected-utility function* if $U(\beta) = \sum_{b \in B} \beta(b)\, U(b)$.

- A *finite additive EU representation* is a pair of finite families $w_1, \dots, w_I$ and $v_1, \dots, v_J$ of expected-utility functions such that

    $$V(x) = \sum_{i=1}^{I} \max_{\beta \in x} w_i(\beta) - \sum_{j=1}^{J} \max_{\beta \in x} v_j(\beta)$$

    represents $\succsim$.

- A *weak temptation representation* is a function representing $\succsim$ of the form

    $$V_w(x) = \sum_{i=1}^{I'} q_i \max_{\beta \in x} \big[u(\beta) - c_i(\beta, x)\big] + \sum_{i=I'+1}^{I} \max_{\beta \in x} \big[-c_i(\beta, x)\big], \qquad c_i(\beta, x) = \sum_{j \in J_i} \max_{\beta' \in x} v_j(\beta') - \sum_{j \in J_i} v_j(\beta),$$

    with $1 \le I' \le I$, $q_i > 0$ for $i \le I'$, $\sum_{i=1}^{I'} q_i = 1$, finite index sets $J_i$, and $u$ and every $v_j$ expected-utility functions.

- The preference satisfies *desire for commitment* if every menu $x$ contains some $\alpha$ with $\{\alpha\} \succsim x$.

**Theorem.** $\succsim$ has a weak temptation representation if and only if it has a finite additive EU representation and satisfies desire for commitment.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Desire for commitment decomposes the positive states](desire-for-commitment-decomposes-positive-states.md)

If the given finite additive EU representation has no positive states ($I = 0$), add the zero expected-utility function as a positive state. Then $u = -\sum_j v_j$, and $a_1 = 1$, $b_{1j} = 1$, $c_1 = 0$ is the decomposition, so the lemma's hypothesis $I \ge 1$ costs nothing.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>.
    - Locations: Section 3 (Definition 4); Section 4.1 (Axiom 3, Theorem 2); Appendix D (proof of Theorem 2, which uses Lemma 6).
    - The condition $I' \ge 1$ is forced by $\sum_{i \le I'} q_i = 1$.
    - The source writes its preference relation on menus as $\succ$ with weak part $\succeq$; the page writes $\succsim$.
