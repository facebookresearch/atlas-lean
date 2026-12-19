# Temptation representations satisfy approximate improvements are chosen

*Setting.* Let $B$ be a finite nonempty set of prizes, $\Delta(B)$ the set of lotteries on $B$, and $R$ a preference relation on the set of closed nonempty subsets of $\Delta(B)$ (menus): $x \mathrel{R} y$ means that $x$ is weakly preferred to $y$, and $x \succ y$ means $x \mathrel{R} y$ and not $y \mathrel{R} x$. A function $U : \Delta(B) \to \mathbb R$ is an *expected-utility function* if $U(\beta) = \sum_{b} \beta(b)\, U(b)$. The *best commitments* in a menu $x$ are

$$B(x) = \{\alpha \in x : \{\alpha\} \mathrel{R} \{\alpha'\} \text{ for all } \alpha' \in x\}.$$

A lottery $\beta$ is an *approximate improvement* for $x$ if $\beta$ lies in the closure of $\{\beta' : x \cup \{\beta'\} \succ x\}$. The preference satisfies *approximate improvements are chosen* (AIC) if, whenever $\beta$ is an approximate improvement for $x$, $x' \subseteq x$ is a menu and $\alpha \in B(x')$ has $\{\alpha\} \succ \{\beta\}$, then $\{\alpha\} \succ x' \cup \{\beta\}$.

A *temptation representation* is a function representing $R$ of the form

$$V_T(x) = \sum_{i=0}^{I-1} q_i \max_{\beta \in x} \big[u(\beta) - c_i(\beta, x)\big], \qquad c_i(\beta, x) = \sum_{j=0}^{m_i - 1} \max_{\beta' \in x} v_{i,j}(\beta') - \sum_{j=0}^{m_i - 1} v_{i,j}(\beta),$$

with natural numbers $I$ and $m_i$, $q_i > 0$, $\sum_i q_i = 1$, and $u$ and every $v_{i,j}$ expected-utility functions.

**Lemma.** If $R$ has a temptation representation, then it satisfies AIC.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix E, Lemma 7 and its proof (pp. 964–965).
