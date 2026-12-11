# Temptation representations satisfy approximate improvements are chosen

*Setting.* Let $B$ be a finite nonempty set of prizes, $\Delta(B)$ the set of lotteries on $B$, and $\succsim$ a preference on the set of closed nonempty subsets of $\Delta(B)$ (menus). A function $U : \Delta(B) \to \mathbb R$ is an *expected-utility function* if $U(\beta) = \sum_{b} \beta(b)\, U(b)$. The *best commitments* in a menu $x$ are

$$B(x) = \{\alpha \in x : \{\alpha\} \succsim \{\alpha'\} \text{ for all } \alpha' \in x\}.$$

A lottery $\beta$ is an *approximate improvement* for $x$ if $\beta$ lies in the closure of $\{\beta' : x \cup \{\beta'\} \succ x\}$. The preference satisfies *approximate improvements are chosen* (AIC) if, whenever $\beta$ is an approximate improvement for $x$, $x' \subseteq x$ is a menu and $\alpha \in B(x')$ has $\{\alpha\} \succ \{\beta\}$, then $\{\alpha\} \succ x' \cup \{\beta\}$.

A *temptation representation* is a function representing $\succsim$ of the form

$$V_T(x) = \sum_{i=1}^{I} q_i \max_{\beta \in x} \big[u(\beta) - c_i(\beta, x)\big], \qquad c_i(\beta, x) = \sum_{j \in J_i} \max_{\beta' \in x} v_j(\beta') - \sum_{j \in J_i} v_j(\beta),$$

with $q_i > 0$, $\sum_i q_i = 1$, finite index sets $J_i$, and $u$ and every $v_j$ expected-utility functions.

**Lemma.** If $\succsim$ has a temptation representation, then it satisfies AIC.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

None beyond the statement prerequisites. The source's argument:

- From $x \cup \{\beta_n\} \succ x$ with $\beta_n \to \beta$, pass to a subsequence along which a single state $i^*$ has

    $$u(\beta_n) + \sum_{j \in J_{i^*}} v_j(\beta_n) > \max_{\gamma \in x}[u(\gamma) + \sum_{j \in J_{i^*}} v_j(\gamma)].$$

- In the limit $\beta$ is (weakly) chosen in state $i^*$ from $x' \cup \{\beta\}$.
- So

    $$V_T(x' \cup \{\beta\}) \le q_{i^*} u(\beta) + (1 - q_{i^*}) u(\alpha) < u(\alpha),$$

    using $c_i \ge 0$, $q_{i^*} > 0$ and $\{\alpha\} \succ \{\beta\}$.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix E, Lemma 7 and its proof (pp. 964–965).
