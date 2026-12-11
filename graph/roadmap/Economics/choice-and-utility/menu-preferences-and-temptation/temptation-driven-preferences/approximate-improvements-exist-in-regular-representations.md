# A positive-state maximizer is an approximate improvement for an enlarged menu

*Setting.* Let $B$ be a finite nonempty set of prizes, $\Delta(B)$ the set of lotteries on $B$, and $\succsim$ a preference on the set of closed nonempty subsets of $\Delta(B)$ (menus). A function $U : \Delta(B) \to \mathbb R$ is an *expected-utility function* if $U(\beta) = \sum_{b} \beta(b)\, U(b)$. The *best commitments* in a menu $x$ are

$$B(x) = \{\alpha \in x : \{\alpha\} \succsim \{\alpha'\} \text{ for all } \alpha' \in x\}.$$

A lottery $\beta$ is an *approximate improvement* for $x$ if $\beta$ lies in the closure of $\{\beta' : x \cup \{\beta'\} \succ x\}$. The preference satisfies *approximate improvements are chosen* (AIC) if, whenever $\beta$ is an approximate improvement for $x$, $x' \subseteq x$ is a menu and $\alpha \in B(x')$ has $\{\alpha\} \succ \{\beta\}$, then $\{\alpha\} \succ x' \cup \{\beta\}$.

A *regular finite additive EU representation* is a pair of finite families $w_1, \dots, w_I$ and $v_1, \dots, v_J$ of expected-utility functions with $I \ge 1$ and $J \ge 1$, none constant and no two representing the same preference over $\Delta(B)$, such that

$$V(x) = \sum_{i} \max_{\beta \in x} w_i(\beta) - \sum_{j} \max_{\beta \in x} v_j(\beta)$$

represents $\succsim$. A lottery is *interior* if it gives every prize positive probability.

**Lemma.** Suppose $\succsim$ has a regular finite additive EU representation. Let $\beta$ be interior and let $x$ be a menu such that $w_i(\beta) = \max_{\alpha \in x \cup \{\beta\}} w_i(\alpha)$ for some $i$. Then there is a finite set $x'$ of lotteries such that $\beta$ is an approximate improvement for $x \cup x'$.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

None beyond the statement prerequisites. The source's construction:

- Choose $\hat\beta$ near $\beta$ with $w_i(\hat\beta) > w_i(\beta)$, possible since $\beta$ is interior and $w_i$ is not constant.
- For each $j$ with $\max\{v_j(\beta), v_j(\hat\beta)\} > \max_x v_j$, pick $\gamma_j$ with $v_j(\gamma_j) > v_j(\beta)$ and $w_i(\gamma_j) < w_i(\beta)$. Regularity makes the two indifference curves through $\beta$ cross.
- Points $\beta_\lambda = \lambda \beta + (1-\lambda)\hat\beta$ with $\lambda$ near $1$ raise $V$ on $x \cup x'$.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix E, the definition of a regular representation (p. 965), and Lemma 8 and its proof (pp. 965–966).
    - The lemma says "there exists $x'$". The constructed $x'$ is a finite, possibly empty, set of lotteries, so $x \cup x'$ is a menu.
