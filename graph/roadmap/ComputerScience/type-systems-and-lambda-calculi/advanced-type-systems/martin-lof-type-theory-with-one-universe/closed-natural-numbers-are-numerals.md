# Canonicity for closed natural numbers in λΠUN

Work in λΠUN with dependent functions and $\eta$-equality, one Russell universe $\mathsf U$ and natural numbers $\mathsf N$ with recursion into the universe.
Write $\epsilon$ for the empty context. Define the numeral $\overline{0}=\mathsf{zero}$ and $\overline{n+1}=\mathsf{suc}\,\overline n$ for $n\in\mathbb N$.

For every closed term $t$ with $\epsilon\vdash t:\mathsf N$, there is an $n\in\mathbb N$ such that

$$
\epsilon\vdash t=\overline n:\mathsf N.
$$

The equality is judgemental equality of terms at $\mathsf N$.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)

## Proof depends on

- [Derivable judgements are reducible in λΠUN](reducibility-of-derivable-judgements.md)
- [Kripke reducibility for λΠUN](kripke-reducibility.md): the inductive natural number clause.
- [Typed weak head reduction in λΠUN](typed-weak-head-reduction-in-lambda-pi-u-n.md): inclusion of reduction in judgemental equality.
- Irrelevance of the reducibility derivation (Lemma 3.5) and exclusion of typed neutrals in the empty context.

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §§2.1–2.2 (Figures 1–4 and Lemma 2.2), §3.2 (natural numbers, p. 23:14), §3.3 (Lemma 3.5), §3.5 (Corollary 3.22) and §3.6 (Theorem 3.24, p. 23:21).
- For the proof prerequisites, see also the authors’ [Agda proof linked from Theorem 3.24](https://mr-ohman.github.io/logrel-mltt/decofconv/Definition.Typed.Consequences.Canonicity.html), `canonicity`, `canonicity′`, `canonicity″`, and [the empty-context case](https://mr-ohman.github.io/logrel-mltt/decofconv/Definition.Typed.Properties.html), `noNe`.
