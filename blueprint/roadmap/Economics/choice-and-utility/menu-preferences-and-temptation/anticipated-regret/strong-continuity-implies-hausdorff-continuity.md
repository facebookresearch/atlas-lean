# Strong continuity with weak order and independence implies Hausdorff continuity

*Setting.* $Z$ is a finite set of prizes with $|Z| \ge 2$. Menus are the nonempty closed subsets of $\Delta(Z)$, with the Euclidean metric on $\Delta(Z)$ and the Hausdorff metric $d_h$ on menus.

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\}$$

and $\sigma_A(u) = \max_{p \in A} u \cdot p$ is the [support function](support-functions-of-menus.md) of a menu $A$. The axioms weak order, strong continuity and independence are as on the page [Additive expected-utility representation of menu preferences](additive-eu-representation-of-menu-preferences.md). A preference $\succsim$ on menus satisfies *continuity* if for every menu $A$ the sets $\{B : B \succsim A\}$ and $\{B : A \succsim B\}$ are closed in the Hausdorff metric topology.

**Lemma.** If $\succsim$ satisfies weak order, strong continuity and independence, then it satisfies continuity.

## Depends on

- [Additive expected-utility representation of menu preferences](additive-eu-representation-of-menu-preferences.md)

## Proof depends on

- [Additive expected-utility representation of menu preferences](additive-eu-representation-of-menu-preferences.md)
- [Support functions of menus](support-functions-of-menus.md)

Proof route: a corollary assuming the additive EU representation theorem (a statement dependency, listed above). It does not supply any part of that theorem's own proof, and that theorem's eventual proof must not use this page.

Proof. The additive EU representation theorem gives a finite signed Borel measure $\nu$ on $\mathcal U$ such that $V(A) = \int_{\mathcal U} \sigma_A\, d\nu$ represents $\succsim$. For menus $A, B$, part 5 of the support-function lemma gives $|\sigma_A(u) - \sigma_B(u)| \le d_h(A, B)$ for every $u \in \mathcal U$, so

$$|V(A) - V(B)| \le |\nu|(\mathcal U)\, d_h(A, B).$$

Thus $V$ is continuous on menus with the Hausdorff metric, and $\{B : B \succsim A\} = \{B : V(B) \ge V(A)\}$ and $\{B : A \succsim B\} = \{B : V(B) \le V(A)\}$ are closed.

The source proves the lemma from the same representation theorem and "the continuity of the additive EU representation, which is proved in" the Supplemental material to Dekel, Lipman, Rustichini and Sarver (2007); the continuity estimate is written here.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix C.1 (pp. 291–292): Axiom 10 (continuity in the Hausdorff metric topology) and Lemma 10 with its one-line proof and footnote 25.
