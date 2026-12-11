# Characterization of temptation representations

*Setting.* Let $B$ be a finite set of prizes and $\Delta(B)$ the set of lotteries on $B$. A *menu* is a closed nonempty subset of $\Delta(B)$, and $\succsim$ is a preference on the set of menus. A function $U : \Delta(B) \to \mathbb R$ is an *expected-utility function* if $U(\beta) = \sum_{b \in B} \beta(b)\, U(b)$. A *finite additive EU representation* is a pair of finite families $w_1, \dots, w_I$ and $v_1, \dots, v_J$ of expected-utility functions such that

$$V(x) = \sum_{i=1}^{I} \max_{\beta \in x} w_i(\beta) - \sum_{j=1}^{J} \max_{\beta \in x} v_j(\beta)$$

represents $\succsim$. A *temptation representation* is a function representing $\succsim$ of the form

$$V_T(x) = \sum_{i=1}^{I} q_i \max_{\beta \in x} \big[u(\beta) - c_i(\beta, x)\big], \qquad c_i(\beta, x) = \sum_{j \in J_i} \max_{\beta' \in x} v_j(\beta') - \sum_{j \in J_i} v_j(\beta),$$

with $q_i > 0$, $\sum_i q_i = 1$, finite index sets $J_i$, and $u$ and every $v_j$ expected-utility functions.

The preference satisfies *desire for commitment* (DFC) if every menu $x$ contains some $\alpha$ with $\{\alpha\} \succsim x$. A lottery $\beta$ is an *approximate improvement* for $x$ if $\beta$ lies in the closure of $\{\beta' : x \cup \{\beta'\} \succ x\}$. The *best commitments* in $x$ are

$$B(x) = \{\alpha \in x : \{\alpha\} \succsim \{\beta\} \text{ for all } \beta \in x\}.$$

The preference satisfies *approximate improvements are chosen* (AIC) if whenever $\beta$ is an approximate improvement for $x$, $x' \subseteq x$ is a menu and $\alpha \in B(x')$ satisfies $\{\alpha\} \succ \{\beta\}$, then $\{\alpha\} \succ x' \cup \{\beta\}$.

**Theorem.** $\succsim$ has a temptation representation if and only if it has a finite additive EU representation and satisfies DFC and AIC.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Temptation representations satisfy approximate improvements are chosen](temptation-representations-satisfy-aic.md)
- [Under AIC a temptation-free menu has no positive-state maximizer outside its best commitments](aic-forbids-positive-state-maximizers-outside-best-commitments.md)
- [Theorem of the alternative for mixed strict and weak linear inequalities](theorem-of-the-alternative-for-mixed-strict-and-weak-inequalities.md)
- [Desire for commitment characterizes weak temptation representations](weak-temptation-representation-characterization.md)

The source's sufficiency argument:

- Appendix E, p. 965, reduces to a regular representation and disposes of the cases $I = 0$ or $J = 0$.
- Pp. 967–969 apply the theorem of the alternative, in its variant with equations, to the system $a_i u + \sum_j b_{ij} v_j + c_i \mathbf 1 = w_i$, $\sum_i a_i = 1$, $\sum_i b_{ij} = 1$, $b_{ij} \ge 0$, $a_i > 0$. The weak part is consistent by the weak-representation theorem.
- In alternative (b), the multipliers build interior lotteries $\alpha_i$ forming a temptation-free menu in which every $\alpha_i$ maximizes $w_i$, while some $\alpha_k$ is not a best commitment. This contradicts the temptation-free-menu lemma.
- The decomposition with every $a_i > 0$ is then turned into a temptation representation exactly as in the proof of the weak-representation theorem.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Section 2 (prizes, lotteries, menus, expected-utility functions, Definition 1), Section 3 (Definition 3, temptation representation), Section 4.1 (Axiom 3 DFC, Definition 5, Axiom 4 AIC, Theorem 1). The source writes its preference relation on menus as $\succ$ with weak part $\succeq$; the page writes $\succsim$ and $\succ$.
