# Universal structured arrows

Let $C$ and $D$ be categories, $T:C\to D$ a functor and $S$ an object of $D$.
A structured arrow $(X,\eta)$, with $X$ an object of $C$ and
$\eta:S\to T(X)$, is **universal** if it is initial in the category of
structured arrows from $S$ to $T$.

This means that for every object $Y$ of $C$ and every arrow $f:S\to T(Y)$
in $D$, there is exactly one morphism $g:X\to Y$ in $C$ such that

$$
T(g)\circ\eta=f.
$$

## Sources

- Mathlib, [`CategoryTheory.StructuredArrow.IsUniversal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/StructuredArrow/Basic.lean#L440-L441) and the unique factorization in [`CategoryTheory.StructuredArrow.IsUniversal.existsUnique`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/StructuredArrow/Basic.lean#L471-L473).
