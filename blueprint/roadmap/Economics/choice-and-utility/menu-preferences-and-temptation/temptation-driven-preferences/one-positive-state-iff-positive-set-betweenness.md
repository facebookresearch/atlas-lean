# One positive state if and only if positive set betweenness

*Setting.* Let $B$ be a finite nonempty set of prizes, $\Delta(B)$ the set of lotteries on $B$, and $\succsim$ a preference on the set of closed nonempty subsets of $\Delta(B)$ (menus). A *finite additive EU representation* of $\succsim$ is a pair of finite families $w_1, \dots, w_I$ and $v_1, \dots, v_J$ of expected-utility functions on $\Delta(B)$ such that

$$V(x) = \sum_{i=1}^{I} \max_{\beta \in x} w_i(\beta) - \sum_{j=1}^{J} \max_{\beta \in x} v_j(\beta)$$

represents $\succsim$; the $w_i$ are its *positive states*. The preference satisfies *positive set betweenness* if $x \succsim y$ implies $x \succsim x \cup y$.

**Lemma.** Suppose $\succsim$ has a finite additive EU representation. Then it has a finite additive EU representation with exactly one positive state ($I = 1$) if and only if it satisfies positive set betweenness.

## Depends on

None beyond the definitions on this page.

## Proof depends on

None beyond the statement prerequisites.

- *Necessity.* For $I = 1$, $V(x \cup y) \le \max\{V(x), V(y)\}$.
- *Canonical reduction.*
    - Drop every constant state; it adds a constant to $V$.
    - Merge equivalent states: if two states are positive affine transforms of each other, $w' = a w + c$ with $a > 0$, then $\max_{\beta \in x} w'(\beta) = a \max_{\beta \in x} w(\beta) + c$. A pair of the same sign combines into one state.
    - A positive state $w$ and a negative state $a w + c$ combine into the single state $(1-a) w$, positive if $a < 1$, negative if $a > 1$, absent if $a = 1$, up to a constant. In general, $\max w - a \max w = (1-a) \max w$.
    - The result is a finite additive EU representation of the same preference in which no state is constant and no two states are positive affine transforms of each other. It has at most as many positive states as the original.
- *Sufficiency.* Suppose the canonical form has $I \ge 2$ positive states. Take a sphere $\hat x$ in the interior of $\Delta(B)$ and let $x$ be the polytope cut out by the tangent half-spaces $\{\beta : w_k(\beta) \le \max_{\hat x} w_k\}$ and $\{\beta : v_j(\beta) \le \max_{\hat x} v_j\}$. In canonical form each tangent point lies strictly inside every other half-space.
    - Lower the $w_i$-half-space by a small $\varepsilon$ to get $y_i$ for $i = 1, 2$.
    - For small $\varepsilon$ every other maximum is unchanged: $\max_{y_i} w_k = \max_x w_k$ for $k \ne i$, and $\max_{y_i} v_j = \max_x v_j$.
    - Hence $x \sim y_1 \cup y_2$ and $x \succ y_i$, so $y_1 \cup y_2 \succ y_i$, contradicting positive set betweenness.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Section 5 (Axiom 5, Lemma 1) and Appendix F (proof of Lemma 1).
    - The page's sufficiency proof uses the canonical reduction above, which drops constant states and merges equivalent positive and negative states; it is written out on the page.
    - The source's argument assumes $I \ge 2$ for contradiction. A representation with $I = 0$ becomes one with $I = 1$ by adding the zero expected-utility function.
    - The source writes its preference relation on menus as $\succ$ with weak part $\succeq$; the page writes $\succsim$.
