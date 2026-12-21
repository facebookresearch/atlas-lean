# Homology modules of a chain complex of $R$-modules: $H_n(C) = \ker \partial_n / \operatorname{im} \partial_{n+1}$, the $n$-cycles modulo the $n$-boundaries

Let $R$ be a ring and let $C = (C_n, \partial_n)_{n \in \mathbb{Z}}$ be a chain complex of $R$-modules. Thus each $C_n$ is an $R$-module, each $\partial_n\colon C_n \to C_{n-1}$ is an $R$-module homomorphism, and $\partial_n \circ \partial_{n+1} = 0$ for all $n$. The *$n$-cycles* of $C$ form the submodule $Z_n(C) = \ker \partial_n$ of $C_n$. The *$n$-boundaries* form the submodule $B_n(C) = \operatorname{im} \partial_{n+1}$ of $C_n$. Since $\partial_n \partial_{n+1} = 0$, we have $B_n(C) \subseteq Z_n(C)$. The *$n$-th homology module* of $C$ is the quotient $R$-module

$$H_n(C) = Z_n(C)/B_n(C) = \ker \partial_n / \operatorname{im} \partial_{n+1}.$$

The class of a cycle $z$ in $H_n(C)$ is written $[z]$. Chain complexes of abelian groups are the case $R = \mathbb{Z}$, and there $H_n(C)$ is called the $n$-th *homology group* of $C$.

## Expansion

A good expansion of this node links each result it uses: Chain complex of modules over a ring $R$ (of abelian groups when $R = \mathbb{Z}$); For a homomorphism $\varphi\colon M \to N$ of modules over a ring, the image $\varphi(M)$ is a submodule of $N$; Kernel of a homomorphism of modules $\varphi\colon M \to N$ over a ring; Submodule of a module over a ring: an additive subgroup N of the module M with rx ∈ N for all r in the ring and x ∈ N.

## Depends on

- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Ring, not necessarily with an identity element](../../../../Algebra/rings-and-fields/ring.md)

## Sources

- Peter J. Hilton and Urs Stammbach, A Course in Homological Algebra, 2nd edition, Graduate Texts in Mathematics, vol. 4, Springer-Verlag, 1997.
