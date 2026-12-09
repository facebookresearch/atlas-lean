# Quotient chain complex $C/A$ of a chain complex of $R$-modules by a subcomplex $A$: the modules $C_n/A_n$ with the boundary maps induced by $\partial$

Let $R$ be a ring with identity. Let $C = (C_n, \partial_n)_{n \in \mathbb{Z}}$ be a chain complex of $R$-modules, with $R$-module homomorphisms $\partial_n \colon C_n \to C_{n-1}$ satisfying $\partial_{n-1} \circ \partial_n = 0$. Let $A$ be a subcomplex of $C$: each $A_n$ is a submodule of $C_n$ and $\partial_n(A_n) \subseteq A_{n-1}$. The *quotient chain complex* $C/A$ has the quotient module $C_n/A_n$ in degree $n$. Its boundary map $\bar\partial_n \colon C_n/A_n \to C_{n-1}/A_{n-1}$ is the $R$-module homomorphism induced by $\partial_n$ on quotient modules, $\bar\partial_n(c + A_n) = \partial_n c + A_{n-1}$. It is well defined because $\partial_n(A_n) \subseteq A_{n-1}$, and $\bar\partial_{n-1} \circ \bar\partial_n = 0$ because $\partial_{n-1} \circ \partial_n = 0$. Chain complexes of abelian groups and their quotients are the case $R = \mathbb{Z}$.

## Expansion

A good expansion of this node links each result it uses: Chain complex of modules over a ring $R$ (of abelian groups when $R = \mathbb{Z}$); Subcomplex of a chain complex of $R$-modules: submodules $A_n \subseteq C_n$ with $\partial(A_n) \subseteq A_{n-1}$, a chain complex with the restricted boundary maps; Universal property of the quotient module: a homomorphism $\varphi\colon M \to P$ of modules over a ring whose kernel contains a submodule $N$ induces a unique homomorphism $M/N \to P$ sending $x + N$ to $\varphi(x)$.

## Depends on

- [Quotient module](quotient-module.md)
- [Ring with identity](../rings-and-fields/ring-with-identity.md)

## Sources

- Peter J. Hilton and Urs Stammbach, A Course in Homological Algebra, 2nd edition, Graduate Texts in Mathematics, vol. 4, Springer-Verlag, 1997.
