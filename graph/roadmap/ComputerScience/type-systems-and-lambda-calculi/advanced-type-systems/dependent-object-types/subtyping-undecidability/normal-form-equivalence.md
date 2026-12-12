# Equivalence of original and normal-form subtyping in D<:

For every well-formed $D_{<:}$ context $\Gamma$ and types $S,U$ whose free variables are bound in $\Gamma$, the original rules derive $\Gamma\vdash S<:U$ if and only if the normal-form rules derive $\Gamma\vdash S<:U$. Here the original rules include transitivity, and the normal-form rules include subtyping reflection (SR).

## Depends on

- [The calculus D<:](../the-calculus-d-sub.md)
- [Normal-form subtyping rules](normal-form-rules.md)

## Proof depends on

- [Selection by context lookup](selection-by-context-lookup.md)
- [Transitivity and narrowing in normal form](transitivity-and-narrowing.md)

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, §3, Lemma 2, and §4.6, Theorem 11, p. 9:12.
