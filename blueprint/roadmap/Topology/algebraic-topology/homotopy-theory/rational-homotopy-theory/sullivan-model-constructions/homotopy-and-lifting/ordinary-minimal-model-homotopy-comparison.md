# Homotopy comparison of ordinary minimal models

Given ordinary-coefficient minimal models $\mu:M\to A$ and $\nu:N\to A$, there is a unique Sullivan homotopy class of cochain-algebra maps $c:M\to N$ satisfying $\nu c\simeq\mu$. Every representative of this class is a quasi-isomorphism and has a Sullivan homotopy inverse. Literal equality $\nu c=\mu$ and uniqueness of the representative map are not part of the assertion. The target $A$ may be integer cochain graded.

## Proof sketch

Since $\nu$ is a quasi-isomorphism, its homotopy-class transport bijection gives exactly the required class of $c$. Homotopy invariance on ordinary cohomology gives $H^*(\nu)H^*(c)=H^*(\mu)$, proving that $c$ is a quasi-isomorphism. Its source and target are positive Sullivan sources, so the homotopy-inverse theorem applies. Homotopy-class injectivity proves the stated uniqueness.

## Depends on

- [Ordinary-coefficient minimal Sullivan models](../cohomology-and-induction/ordinary-coefficient-minimal-model.md)
- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)
- [Sullivan homotopy relative to the base](source-cochain-algebra-homotopy.md)

## Proof depends on

- [Sullivan homotopy classes are invariant under quasi-isomorphism](quasi-isomorphism-sullivan-homotopy-class-transport.md)
- [Sullivan homotopic maps induce the same cohomology map](sullivan-homotopy-cohomology-invariance.md)
- [A Sullivan quasi-isomorphism has a homotopy inverse](sullivan-quasi-isomorphism-homotopy-inverse.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Corollary 3.6 p285; §5 ordinary model comparison pp288–290, with the class/representative distinction retained.
