# Transitivity and narrowing in D<: normal form

Write $S\preceq_\Gamma U$ for derivability in the normal-form rules, and $h(L,T)$ for the declaration hierarchy with list of lower bounds $L$ and final type $T$. For well-formed contexts and types closed in their respective contexts, the following four properties hold simultaneously, for every middle type $T$ and every pair of derivations of the indicated premises:

1. **Transitivity.** If $S\preceq_\Gamma T$ and $T\preceq_\Gamma U$, then $S\preceq_\Gamma U$.
2. **Narrowing.** If $S\preceq_\Gamma T$ and $S'\preceq_{\Gamma;x:T;\Delta} U'$, then $S'\preceq_{\Gamma;x:S;\Delta} U'$. The suffix $\Delta$ is unchanged.
3. For any finite list $L$ and types $V,B,U$, if $V\preceq_\Gamma h(L,\{A:B..T\})$ and $T\preceq_\Gamma U$, then $V\preceq_\Gamma h(L,\{A:B..U\})$.
4. For any finite list $L$ and types $V,S,B$, if $S\preceq_\Gamma T$ and $V\preceq_\Gamma h(L,\{A:T..B\})$, then $V\preceq_\Gamma h(L,\{A:S..B\})$.

## Depends on

- [Normal-form subtyping rules](normal-form-rules.md)
- [Type declaration hierarchies](declaration-hierarchies.md)

## Proof depends on

None.

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, §4.6, Theorem 10 (all four clauses), pp. 9:10–12.
