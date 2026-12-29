# A Frey exponent cannot satisfy Fermat's Last Theorem

Let $(a,b,c,p)$ be a Frey package: $a,b,c$ are nonzero integers, $p\ge 5$ is prime,
$a^p+b^p=c^p$, $\gcd(a,b)=1$, $a\equiv 3\pmod 4$ and $2\mid b$.
Let $n$ be any natural number, including zero. If $u^n+v^n\ne w^n$ for all
positive integers $u,v,w$, then $p\ne n$.

## Depends on

- [Frey package](../frey-curves/frey-package.md)
- [Fermat's assertion at a fixed exponent](../../../../NumberTheory/diophantine-equations/higher-degree-equations/fermat-assertion-at-a-fixed-exponent.md)

## Proof depends on

- [Equivalence of the natural and integer forms](../../../../NumberTheory/diophantine-equations/higher-degree-equations/fermat-natural-and-integer-forms.md)

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [the package data](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FLTPrelim_FreyPackage.lean#L17-L38) and [the private lemma `FreyPackage.p_ne_of_fermatLastTheoremFor_K`](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FreyPackage_frey_no_cofixed_small.lean#L16-L21). See [verification of the Lean development](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#L30-L46).
