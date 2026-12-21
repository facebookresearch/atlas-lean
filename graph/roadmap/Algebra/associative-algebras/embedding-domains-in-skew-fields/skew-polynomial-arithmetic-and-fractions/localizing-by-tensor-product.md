# Tensoring with a localized semiring localizes a semimodule

Let $R$ be a commutative semiring, $S$ a multiplicative submonoid of $R$, and $M$ an $R$-semimodule. The submonoid $S$ may contain $0$. Let $B$ be a commutative semiring with an $R$-algebra structure whose structure map exhibits $B$ as the localization of $R$ at $S$.

The $R$-linear map

$$
j:M\longrightarrow B\otimes_R M,\qquad m\longmapsto 1\otimes m
$$

exhibits the tensor product as the localization of $M$ at $S$. Explicitly:

- For each $s\in S$, multiplication by $s$ on $B\otimes_R M$ is an invertible $R$-linear endomorphism.
- For each $q\in B\otimes_R M$, there are $s\in S$ and $m\in M$ with $sq=j(m)$.
- If $m,n\in M$ satisfy $j(m)=j(n)$, then $sm=sn$ for some $s\in S$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalization.tensorProduct_isLocalizedModule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/BaseChange.lean#L98 "IsLocalization.tensorProduct_isLocalizedModule"), with [the localization hypothesis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Defs.lean#L108 "isLocalization_iff") and [the three conditions for a localized semimodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LocalizedModule/Basic.lean#L536 "IsLocalizedModule").
