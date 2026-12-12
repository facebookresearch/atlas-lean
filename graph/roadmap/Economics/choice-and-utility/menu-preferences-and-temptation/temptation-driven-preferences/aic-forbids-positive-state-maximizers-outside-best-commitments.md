# Under AIC a temptation-free menu has no positive-state maximizer outside its best commitments

*Setting.* Let $B$ be a finite nonempty set of prizes, $\Delta(B)$ the set of lotteries on $B$, and $\succsim$ a preference on the set of closed nonempty subsets of $\Delta(B)$ (menus). A function $U : \Delta(B) \to \mathbb R$ is an *expected-utility function* if $U(\beta) = \sum_{b} \beta(b)\, U(b)$. The *best commitments* in a menu $x$ are

$$B(x) = \{\alpha \in x : \{\alpha\} \succsim \{\alpha'\} \text{ for all } \alpha' \in x\}.$$

A lottery $\beta$ is an *approximate improvement* for $x$ if $\beta$ lies in the closure of $\{\beta' : x \cup \{\beta'\} \succ x\}$. The preference satisfies *approximate improvements are chosen* (AIC) if, whenever $\beta$ is an approximate improvement for $x$, $x' \subseteq x$ is a menu and $\alpha \in B(x')$ has $\{\alpha\} \succ \{\beta\}$, then $\{\alpha\} \succ x' \cup \{\beta\}$.

A *regular finite additive EU representation* is a pair of finite families $w_1, \dots, w_I$ and $v_1, \dots, v_J$ of expected-utility functions with $I \ge 1$ and $J \ge 1$, none constant and no two representing the same preference over $\Delta(B)$, such that

$$V(x) = \sum_{i} \max_{\beta \in x} w_i(\beta) - \sum_{j} \max_{\beta \in x} v_j(\beta)$$

represents $\succsim$. A lottery is *interior* if it gives every prize positive probability.

A menu $x$ is *temptation-free* if some $\alpha \in B(x)$ has $\{\alpha\} \sim x$.

**Lemma.** Suppose $\succsim$ satisfies AIC and has a regular finite additive EU representation. Let $\beta$ be interior and let $x$ be a menu such that $x \cup \{\beta\}$ is temptation-free and $\beta \notin B(x \cup \{\beta\})$. Then no $i$ has $w_i(\beta) = \max_{\alpha \in x \cup \{\beta\}} w_i(\alpha)$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [A positive-state maximizer is an approximate improvement for an enlarged menu](approximate-improvements-exist-in-regular-representations.md)

If some $i$ had $w_i(\beta) = \max_{x \cup \{\beta\}} w_i$, then $\beta$ would be an approximate improvement for some enlarged menu. Since $\beta$ is not a best commitment, AIC would make $x \cup \{\beta\}$ not temptation-free.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix E, the definition of temptation-free (p. 966), and Lemma 9 and its proof (pp. 966–967).
    - The source's one-line proof applies AIC to the menu $x \cup x'$ given by Lemma 8 together with the subset $x \subseteq x \cup x'$. The step from "$\{\alpha\} \succ x \cup \{\beta\}$ for $\alpha \in B(x)$" to "not temptation-free" uses that $B(x \cup \{\beta\}) \subseteq B(x)$ when $\beta \notin B(x \cup \{\beta\})$.
