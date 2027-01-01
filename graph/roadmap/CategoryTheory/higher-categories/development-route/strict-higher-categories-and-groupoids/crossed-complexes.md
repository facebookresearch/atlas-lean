# Crossed complexes over groupoids

A *crossed complex* $C$ consists of the following data.

- A small groupoid $C_1$ with set of objects $C_0$. Write $C_1(x)$ for the group of its automorphisms of the object $x$.
- For every $n \ge 2$ and every $x \in C_0$ a group $C_n(x)$, which is abelian for $n \ge 3$.
- For every $n \ge 2$ an action of the groupoid $C_1$ on the groups $C_n(x)$: a morphism $c \colon x \to y$ of $C_1$ gives a group isomorphism $C_n(x) \to C_n(y)$, $a \mapsto {}^c a$, compatible with composition and identities.
- For every $n \ge 2$ and $x \in C_0$ a group homomorphism $\delta \colon C_n(x) \to C_{n-1}(x)$.

They satisfy the following axioms, where $C_1$ acts on the groups $C_1(x)$ by conjugation.

1. Every $\delta$ is compatible with the actions of $C_1$: $\delta({}^c a) = {}^c(\delta a)$.
2. $\delta \delta \colon C_n(x) \to C_{n-2}(x)$ is trivial for $n \ge 3$.
3. For $a \in C_2(x)$ the element $\delta a \in C_1(x)$ acts on $C_2(x)$ as conjugation by $a$, and it acts trivially on $C_n(x)$ for $n \ge 3$.

A *morphism of crossed complexes* $f \colon C \to D$ is a functor of groupoids $C_1 \to D_1$, with object map $f_0 \colon C_0 \to D_0$, together with group homomorphisms $C_n(x) \to D_n(f_0(x))$ for $n \ge 2$ and $x \in C_0$, compatible with the maps $\delta$ and with the actions.

## Depends on

- [Groupoid](../../../examples-of-categories/groupoids-and-connected-categories/groupoid.md)
- [Functor](../../../categories-and-functors/functor.md), for morphisms of crossed complexes
- [Group](../../../../GroupTheory/group-basics/group.md)

## Proof depends on

None.

## Expansion

A good expansion first finds the definition in Section 3 of the paper of Brown and Higgins and compares it with the one above, in particular the side on which the groupoid acts, then gives a page for crossed modules over groupoids, the part of the definition in dimensions $0$, $1$ and $2$.

## Sources

- R. Brown and P. J. Higgins, *The equivalence of ∞-groupoids and crossed complexes*, Cahiers de Topologie et Géométrie Différentielle Catégoriques 22 (1981), 371–386, Section 3 (not read; unverified).
