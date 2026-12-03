# A menu preference has a Lipschitz affine representation on support functions

*Setting.* $Z$ is a finite set of prizes with $|Z| \ge 2$. Menus are the nonempty closed subsets of $\Delta(Z)$, with the Euclidean metric on $\Delta(Z)$, the Hausdorff metric $d_h$ on menus and the mixture

$$\alpha A + (1-\alpha) B = \{\alpha p + (1-\alpha) q : p \in A, q \in B\}.$$

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and $\sigma_A(u) = \max_{p \in A} u \cdot p$ is the [support function](support-functions-of-menus.md) of a menu $A$, an element of the space $C(\mathcal U)$ of continuous real functions on $\mathcal U$ with the sup norm $\|\cdot\|_\infty$. Write $\mathcal A^c$ for the convex menus and $\Sigma = \{\sigma_A : A \in \mathcal A^c\}$. Since

$$\sigma_{\lambda A + (1-\lambda) B} = \lambda \sigma_A + (1-\lambda) \sigma_B,$$

$\Sigma$ is a convex subset of $C(\mathcal U)$, and it contains $0 = \sigma_{\{p^*\}}$ for the uniform lottery $p^*$.

A function $W : \Sigma \to \mathbb R$ is called *linear* here when

$$W(\lambda \sigma + (1-\lambda) \sigma') = \lambda W(\sigma) + (1-\lambda) W(\sigma')$$

for all $\sigma, \sigma' \in \Sigma$ and $\lambda \in [0, 1]$, and $W(0) = 0$. It is *Lipschitz* when $|W(\sigma) - W(\sigma')| \le \kappa \|\sigma - \sigma'\|_\infty$ for some constant $\kappa$ and all $\sigma, \sigma' \in \Sigma$.

The axioms on a preference $\succsim$ over menus are weak order, strong continuity and independence, as stated on the page [Additive expected-utility representation of menu preferences](additive-eu-representation-of-menu-preferences.md).

**Lemma.** If $\succsim$ satisfies weak order, strong continuity and independence, there is a Lipschitz linear $W : \Sigma \to \mathbb R$ such that for all convex menus $A, B$,

$$W(\sigma_A) \ge W(\sigma_B) \iff A \succsim B.$$

## Depends on

- [Support functions of menus](support-functions-of-menus.md)
- [Additive expected-utility representation of menu preferences](additive-eu-representation-of-menu-preferences.md)

## Proof depends on

- [Additive expected-utility representation of menu preferences](additive-eu-representation-of-menu-preferences.md)

Proof route: a corollary assuming the additive EU representation theorem (a statement dependency, listed above). It does not supply any part of that theorem's own proof, and that theorem's eventual proof must not use this page.

Proof. By the additive EU representation theorem there is a finite signed Borel measure $\nu$ on $\mathcal U$ such that

$$V(A) = \int_{\mathcal U} \max_{p \in A} u(p)\, \nu(du) = \int_{\mathcal U} \sigma_A\, d\nu$$

represents $\succsim$. Put $W(\sigma) = \int_{\mathcal U} \sigma\, d\nu$ for $\sigma \in \Sigma$. It is the restriction of a linear functional on $C(\mathcal U)$, so it is linear in the sense above, with $W(0) = 0$. It is Lipschitz with $\kappa = |\nu|(\mathcal U)$, the total variation of $\nu$, because

$$|\int (\sigma - \sigma')\, d\nu| \le |\nu|(\mathcal U)\, \|\sigma - \sigma'\|_\infty.$$

Finally $W(\sigma_A) = V(A)$ for every convex menu $A$, so $W$ represents $\succsim$ on $\mathcal A^c$.

The derivation from the additive EU representation is written here. The source quotes the lemma from the representation proof of Dekel, Lipman and Rustichini (2001) and the Supplemental material to Dekel, Lipman, Rustichini and Sarver (2007), where it is the first step toward that representation. The derivation uses only the statement of the additive EU representation theorem, whose proof obligation is stated on that theorem's page.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix A (pp. 288–290): convex menus $\mathcal A^c$, support functions and $\Sigma$, Lemma 7 (p. 290) and footnote 24 (Lipschitz continuity in the sup norm). The page reads the source's "linear functional" on $\Sigma$ as the mixture-linearity with $W(0) = 0$ that the source's Appendix C.1 uses ($v(\alpha p + (1-\alpha) q) = \alpha v(p) + (1-\alpha) v(q)$ and $v(p^*) = W(0) = 0$, p. 293). This reading is the page's.
