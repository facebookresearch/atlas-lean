# Order of the subgroup fixing an intermediate field

Let $E/F$ be a finite Galois extension of fields and let $F\subseteq M\subseteq E$ be an intermediate field. Write $\operatorname{Gal}(E/F)$ for the group of field automorphisms of $E$ that fix $F$ pointwise. Its subgroup

$$
H_M=\{\sigma\in\operatorname{Gal}(E/F):\sigma(x)=x\text{ for every }x\in M\}
$$

has order $|H_M|=[E:M]$, where $[E:M]$ is the dimension of $E$ as a vector space over $M$. The choices $M=F$ and $M=E$ are allowed.

## Sources

- [Mathlib, `IsGalois.card_fixingSubgroup_eq_finrank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Basic.lean#L364-L366).
