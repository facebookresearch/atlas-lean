# Structured arrows from a fixed object: definition

Fix an object $S$ of $D$ and a functor $T:C\to D$. A structured arrow from $S$ to $T$ is an object $c$ of $C$ together with $h:S\to T(c)$. A map to $(c',h')$ is an arrow $u:c\to c'$ with $T(u)\circ h=h'$. Identities and composites are those of $C$.

Source: Mathlib, [`CategoryTheory.StructuredArrow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/StructuredArrow/Basic.lean#L44 "CategoryTheory.StructuredArrow").
