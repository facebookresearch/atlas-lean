# Inducing a category along an object map

Given a type $C$, a category $D$ and an object function $F:C\to D$, the induced category uses $C$ as its object type and uses the arrows $F(x)\to F(y)$ of $D$ as its arrows from $x$ to $y$. Its identities and composites come from $D$.

## Idea

The object map need not be injective: different objects in the induced category may have the very same image, yet their hom-types are still defined.

## Statements

- [Inducing a category along an object map](statement.md) (`CategoryTheory.InducedCategory`)
