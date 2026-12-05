# Karoubi envelope

For a category $\mathcal C$, its **Karoubi envelope** $\operatorname{Kar}(\mathcal C)$
has objects $(X,e)$ with $X\in\mathcal C$ and $e:X\to X$ idempotent. A morphism
$(X,e)\to(Y,d)$ is a map $f:X\to Y$ satisfying

$$
d\circ f\circ e=f.
$$

Composition is composition in $\mathcal C$, and the identity of $(X,e)$ is $e$.
The canonical inclusion sends $X$ to $(X,1_X)$ and acts identically on underlying maps.
The envelope is idempotent complete, without an additive or abelian hypothesis on
$\mathcal C$.

## Sources

- Mathlib, [`CategoryTheory.Idempotents.Karoubi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Idempotents/Karoubi.lean#L42 "CategoryTheory.Idempotents.Karoubi"),
  `Mathlib.CategoryTheory.Idempotents.Karoubi`; morphisms and the category structure
  occur at lines 70–97, the inclusion at line 137, and idempotent completeness at line 211.
