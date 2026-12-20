# Representing base changes along a functor

Given a functor $F:C\to D$, an arrow $f:X\to Y$ of $D$ is relatively representable if for every $a$ in $C$ and $g:F(a)\to Y$ there are $b$ in $C$, $s:b\to a$, and $t:F(b)\to X$ such that $F(b)$, with projections $t$ and $F(s)$, is a pullback of $f$ and $g$.

Source: Mathlib, [`CategoryTheory.Functor.relativelyRepresentable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Representable.lean#L101 "CategoryTheory.Functor.relativelyRepresentable").
