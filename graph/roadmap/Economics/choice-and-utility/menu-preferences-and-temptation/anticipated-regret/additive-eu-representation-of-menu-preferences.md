# Additive expected-utility representation of menu preferences

*Setting.* $Z$ is a nonempty finite set of prizes, menus are the nonempty closed subsets of $\Delta(Z)$ with the Hausdorff metric and the mixture $\alpha A + (1-\alpha) B$, and

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\}.$$

The axioms, writing $d_h$ for the Hausdorff metric:

1. Weak order: $\succsim$ is complete and transitive.
2. Strong continuity: (vNM continuity) if $A \succ B \succ C$, there are $\alpha, \bar\alpha \in (0,1)$ with $\alpha A + (1-\alpha) C \succ B \succ \bar\alpha A + (1-\bar\alpha) C$; and (Lipschitz continuity) there are menus $A^*, A_*$ and $M > 0$ such that for all menus $A, B$ and $\alpha \in (0,1)$ with $d_h(A, B) \le \alpha / M$, $(1-\alpha) A + \alpha A^* \succsim (1-\alpha) B + \alpha A_*$.
3. Independence: if $A \succ B$, then $\alpha A + (1-\alpha) C \succ \alpha B + (1-\alpha) C$ for every menu $C$ and $\alpha \in (0, 1]$.

An *additive EU representation* of a preference $\succsim$ on menus is a finite, countably additive signed Borel measure $\nu$ on $\mathcal U$ such that $V(A) = \int_{\mathcal U} \max_{p \in A} u(p)\, \nu(du)$ represents $\succsim$.

**Theorem.** $\succsim$ has an additive EU representation if and only if it satisfies weak order, strong continuity and independence.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

This is the representation theorem of Dekel, Lipman and Rustichini (2001, Theorem 1), in the form proved in the Supplemental material to Dekel, Lipman, Rustichini and Sarver (2007), as Sarver states it.

No-cycle constraint: the pages "A menu preference has a Lipschitz affine representation on support functions" and "Strong continuity with weak order and independence implies Hausdorff continuity" on this card use the statement of this theorem (they are not linked here, so that this page has no dependency on them). In Dekel, Lipman and Rustichini (2001) and the Supplemental material to Dekel, Lipman, Rustichini and Sarver (2007) the proof of this theorem starts from the Lipschitz linear representation, so any proof bound here later must not depend on those two pages.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 3.1 (Definition 2, Theorem 2, footnote 7). This settles the statement as quoted, not its proof. Footnote 7 says the normalized form is equivalent to the original definition of Dekel, Lipman and Rustichini (2001). (not read; unverified)
