# Comonads in bicategories

For an endomorphism 1-cell $t:a\to a$, a comonad consists of a counit $t\Rightarrow 1_a$ and a comultiplication $t\Rightarrow tt$. Applying the counit to either factor after comultiplication gives the identity on $t$ using the appropriate unitor. Applying comultiplication to either factor gives the same iterated comultiplication after reassociating.

## Idea

These are the comonoid laws in the category of endomorphisms of $a$, with composition of 1-cells as tensor product.

## Statements

- [Comonads in bicategories: definition](statement.md) (`CategoryTheory.Bicategory.Comonad`)
