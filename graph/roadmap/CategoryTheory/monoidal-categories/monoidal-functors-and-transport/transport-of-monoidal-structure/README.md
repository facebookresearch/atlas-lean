# Transport of monoidal structure

For an equivalence $E:C\simeq D$ with chosen quasi-inverse $U$ and monoidal structure on $C$, transport gives a monoidal structure on $D$. Writing $I_C$ for the tensor unit of $C$, the transported unit is $E(I_C)$ and its tensor on $X,Y$ is $E(UX\otimes UY)$; the constraints are carried across the equivalence using its unit and counit.

## Idea

The step back through $U$ puts both inputs in the category where the tensor is known. The equivalence isomorphisms remove the extra round trips in triple products.

## Statements

- [Transport of monoidal structure](statement.md) (`CategoryTheory.Monoidal.transport`)
