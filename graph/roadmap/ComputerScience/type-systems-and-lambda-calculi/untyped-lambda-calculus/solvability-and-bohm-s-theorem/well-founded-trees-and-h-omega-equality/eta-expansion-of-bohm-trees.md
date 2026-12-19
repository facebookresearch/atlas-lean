# Possibly infinite η-expansion of Böhm trees

The Böhm tree $BT(M)$ is $\bot$ if $M$ is unsolvable. Otherwise read off a head normal form $\lambda \vec x.y\,M_1\cdots M_k$:
its root is $\lambda\vec x.y$, and its ordered children are $BT(M_1),\ldots,BT(M_k)$.

For Böhm-like trees write $U\preceq V$ when $V$ is a possibly infinite η-expansion of $U$. This is
the greatest relation satisfying the following unfolding, up to renaming bound variables. Either both
trees are $\bot$, or they have forms

$$
U=\lambda\vec x.y\,U_1\cdots U_k,\qquad V=\lambda\vec x\,z_1\ldots z_m.y\,V_1\cdots V_k W_1\cdots W_m,
$$

where $k,m\ge0$, the new binders $z_i$ are distinct and fresh for $y$ and for the $U_j,V_j$, each $U_j\preceq V_j$,
and the one-node tree for $z_i$ satisfies $z_i\preceq W_i$. There is no finite bound on the depth of
this coinductive expansion.

## Depends on

- [Head normal forms and solvable terms](../head-normal-forms-and-solvable-terms.md)
- [η-reduction and βη-conversion](../../beta-reduction-and-confluence/eta-reduction-and-beta-eta-conversion.md)

## Proof depends on

None.

## Sources

- B. Intrigila, G. Manzonetto and A. Polonsky, “Degrees of Extensionality in the Theory of Böhm Trees and Sallé’s Conjecture”, *Logical Methods in Computer Science* 15(1:6) (2019), [published text (arXiv:1802.07320v3)](https://arxiv.org/pdf/1802.07320v3), Definitions 1.9, 1.11 and 2.7.
