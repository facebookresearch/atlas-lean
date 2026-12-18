# Quasi-coherent modules on an algebraic space

Let $S$ be a scheme and let $X$ be an [algebraic space](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) over $S$, with structure sheaf $\mathcal O_X$ on its small étale site $X_{\mathrm{\acute et}}$. A sheaf $\mathcal F$ of $\mathcal O_X$-modules on $X_{\mathrm{\acute et}}$ is *quasi-coherent* if every object $U$ of $X_{\mathrm{\acute et}}$ has a covering $\{U_i \to U\}$ in $X_{\mathrm{\acute et}}$ such that each restriction $\mathcal F|_{U_i}$ has a presentation $\bigoplus_{j \in J_i} \mathcal O_X|_{U_i} \to \bigoplus_{k \in K_i} \mathcal O_X|_{U_i} \to \mathcal F|_{U_i} \to 0$ by direct sums of copies of $\mathcal O_X|_{U_i}$.

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)

## Proof depends on

None.

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>: Properties of Spaces, Definition 66.29.1 (Tag 03G9), and Modules on Sites, Definition 18.23.1 (Tag 03DL).
