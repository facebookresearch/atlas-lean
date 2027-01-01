# The mate of the inverse comparison of left adjoints

Let $C,D,E$ be categories. Fix [adjunctions](../adjunction.md) $L\dashv R$, $M\dashv S$ and $F\dashv G$ with $L:C\to D$, $M:D\to E$ and $F:C\to E$. Put $H=M\circ L$ and $K=R\circ S$. For a natural isomorphism $e:K\cong G$, let $a:H\cong F$ be [the comparison isomorphism for the composite of left adjoints](left-adjoint-comp-iso.md).

Under the [mate correspondence](mates-under-adjunctions/statement.md) for $H\dashv K$ and $F\dashv G$, the inverse map $a^{-1}:F\to H$ has mate equal to the forward map $e:K\to G$. In components, if $\eta^F$ is the unit of $F\dashv G$ and $\varepsilon^H$ is the counit of $H\dashv K$, then for every object $Y$ of $E$,

$$
G(\varepsilon^H_Y)\circ G((a^{-1})_{K Y})\circ\eta^F_{K Y}=e_Y.
$$

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`CategoryTheory.Adjunction.conjugateEquiv_leftAdjointCompIso_inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/CompositionIso.lean#L80-L85), with [the categories](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/CompositionIso.lean#L28-L34) and [the three adjunctions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/CompositionIso.lean#L55-L57). The component notation unfolds [conjugation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Mates.lean#L256-L275) and [the forward mate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Mates.lean#L83-L92).
