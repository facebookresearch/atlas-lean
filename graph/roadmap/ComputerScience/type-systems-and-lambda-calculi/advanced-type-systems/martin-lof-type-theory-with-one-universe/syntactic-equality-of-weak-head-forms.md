# Syntactic equality of type heads for λΠUN

In a context $\Gamma$ of λΠUN, write $\equiv$ for literal equality of expressions, as distinct from judgemental equality $=$.

1. For any expression $A$, if $\Gamma \vdash \mathsf{U} = A$, then $\mathsf{U} \equiv A$.
2. For $A$ in weak head normal form, if $\Gamma \vdash \mathsf{N} = A$, then $\mathsf{N} \equiv A$.
3. For $A$ in weak head normal form and $K$ neutral, if $\Gamma \vdash K = A$, then $M \equiv A$ for some neutral $M$.
4. For $A$ in weak head normal form, if $\Gamma \vdash \Pi\,F\,G = A$, then $\Pi\,H\,E \equiv A$ for some expressions $H,E$.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)

## Proof depends on

- [Typed weak head reduction in λΠUN](typed-weak-head-reduction-in-lambda-pi-u-n.md): a weak head normal form cannot take a reduction step.
- Reducibility of derivable equalities and independence of the chosen reducibility derivation (Corollary 3.22 and Lemma 3.5).

## Remarks

For a related result, see [Weak head normalization for λΠUN](weak-head-normalization-for-lambda-pi-u-n.md).

## Expansion

This page becomes ready once:

- The Kripke logical relation of reducibility for λΠUN, the corollary that every well-formed object, derivable equalities included, is reducible, and the irrelevance of reducibility derivations (Corollary 3.22 and Lemma 3.5 of the source) (proof prerequisites; not yet stated)

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §2.1, Figure 1 and the notation below it (p. 23:4), and §3.6, Theorem 3.29 (p. 23:22); proof inputs in Corollary 3.22 and Lemma 3.5, with Lemma 2.4 (p. 23:8) for weak head normal forms. For the related result, see §3.6, Theorem 3.28 (p. 23:22).
- The authors’ accompanying Agda development, [`Definition.Typed.Consequences.Equality`](https://mr-ohman.github.io/logrel-mltt/decofconv/Definition.Typed.Consequences.Equality.html), `U≡A`, `ℕ≡A`, `ne≡A` and `Π≡A` for the four cases, with `whnfRed*` for a reduction that starts at a weak head normal form.
