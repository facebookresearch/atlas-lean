# A Lipschitz linear functional on support functions extends uniquely to all continuous functions

*Setting.* $Z$ is a finite set with $|Z| \ge 2$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and $C(\mathcal U)$ is the space of continuous real functions on $\mathcal U$ with the sup norm $\|\cdot\|_\infty$. For a nonempty closed $A \subseteq \Delta(Z)$, $\sigma_A(u) = \max_{p \in A} u \cdot p$ is its [support function](support-functions-of-menus.md);

$$\Sigma = \{\sigma_A : A \subseteq \Delta(Z) \text{ nonempty closed convex}\}.$$

A function $W : \Sigma \to \mathbb R$ is *linear* when

$$W(\lambda \sigma + (1-\lambda) \sigma') = \lambda W(\sigma) + (1-\lambda) W(\sigma')$$

for $\sigma, \sigma' \in \Sigma$, $\lambda \in [0,1]$, and $W(0) = 0$ (here $0 = \sigma_{\{p^*\}}$, $p^*$ the uniform lottery); it is *Lipschitz* when $|W(\sigma) - W(\sigma')| \le \kappa \|\sigma - \sigma'\|_\infty$ for some $\kappa$ and all $\sigma, \sigma' \in \Sigma$.

**Lemma.** Every Lipschitz linear $W : \Sigma \to \mathbb R$ has exactly one continuous linear extension $\bar W : C(\mathcal U) \to \mathbb R$.

## Depends on

- [Support functions of menus](support-functions-of-menus.md)

## Proof depends on

- [Support functions of menus](support-functions-of-menus.md)
- [Differences of support functions are dense](differences-of-support-functions-are-dense.md)


## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix A (pp. 290–291): Lemma 8 ("Any Lipschitz continuous linear functional $W : \Sigma \to \mathbb R$ has a unique continuous linear extension to $C(\mathcal U)$"), the construction of $H$, $H^*$ and $\hat W$, and its outline of the proof in the Supplemental material to Dekel, Lipman, Rustichini and Sarver (2007), Lemma 11. Linearity on $\Sigma$ is read as on the [support-function representation page](support-function-representation-of-menu-preferences.md): mixture-linearity with $W(0) = 0$. (not read; unverified)
