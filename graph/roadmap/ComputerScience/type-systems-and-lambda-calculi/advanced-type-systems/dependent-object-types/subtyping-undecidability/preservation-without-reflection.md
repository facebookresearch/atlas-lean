# Arrow-free subtyping is preserved without subtyping reflection

Let $\Gamma$ be a well-formed $F_{<:}^{-}$ context and let $S,U$ be arrow-free types whose free variables are bound in $\Gamma$. Write $C$ for the context translation into $D_{<:}$ and $E$ for its type translation. If $\Gamma\vdash_{F_{<:}^{-}} S<:U$, then there is a derivation of

$$
C(\Gamma)\vdash E(S)<:E(U)
$$

using only Top, Bot, Refl, Bnd, All, Sel1′ and Sel2′ of $D_{<:}$ normal form. In particular, the derivation uses neither subtyping reflection (SR) nor a transitivity rule. All is the full dependent-function rule, not the kernel restriction.

## Depends on

- [Translation of arrow-free types and contexts](arrow-free-translation.md)
- [Normal-form subtyping rules](normal-form-rules.md)

## Proof depends on

None.

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, §4.6, p. 9:13: the paragraph preceding Theorem 14 and its proof reuse the reduction of Theorem 13 without SR. This is its source-to-target implication; the translation is Definition 7 restricted as in §4.3, and the target rules are Figure 4 with SR deleted.
