# Church–Rosser theorem for βη-reduction

Let the untyped λ-terms be taken up to renaming of bound variables. Write $\twoheadrightarrow_{\beta\eta}$ for multi-step βη-reduction (including zero steps), and $=_{\beta\eta}$ for βη-conversion. Multi-step βη-reduction is confluent: if $T\twoheadrightarrow_{\beta\eta} U$ and $T\twoheadrightarrow_{\beta\eta} V$, there exists a term $Z$ with $U\twoheadrightarrow_{\beta\eta} Z$ and $V\twoheadrightarrow_{\beta\eta} Z$. Consequently $U=_{\beta\eta} V$ holds exactly when $U$ and $V$ have a common βη-reduct. In particular two βη-normal reducts of the same term are equal up to bound-variable renaming, because a term with no β- or η-redex has only itself as a reduct.

The two paths in a multi-step peak are paths of parallel βη-steps. The one-parallel-step diamond fills the grid between them, giving a common parallel descendant and hence a common ordinary βη-reduct. The equivalence between confluence and the Church–Rosser property then gives the characterization of conversion.

## Depends on

- [η-reduction and βη-conversion](eta-reduction-and-beta-eta-conversion.md)

## Proof depends on

- [Parallel βη-reduction](parallel-beta-eta-reduction.md)
- [Diamond property of parallel βη-reduction](parallel-beta-eta-diamond.md)
- [The Church–Rosser property is equivalent to confluence](../../../../Logic/first-order-logic/term-rewriting/church-rosser-property-and-confluence.md)

## Informally uses

- [Church–Rosser theorem for β-reduction](church-rosser-theorem-for-beta-reduction.md) — the same proof pattern for β alone, not a substitute for the mixed diamond.

## Sources

- J.-L. Krivine, [*Lambda-Calculus, Types and Models*](https://www.irif.fr/~krivine/articles/Lambda.pdf), translated by R. Cori, author's online edition, Chapter 1, §4, Theorem 1.32 and Proposition 1.35, pp. 25–28.
- [CSLib, `confluent_beta_eta`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/FullBetaEtaConfluence.lean#L94-L101) proves the confluence clause for locally nameless untyped terms by combining separate β and η confluence with a commutation theorem, rather than using the combined parallel diamond.
