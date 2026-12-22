# Substitution in declarative judgements for λΠUN

Let $\Gamma$ and $\Delta$ be well-formed contexts of λΠUN. For a substitution $\sigma$ with $\Delta \vdash \sigma : \Gamma$:

- $\Gamma \vdash A$ implies $\Delta \vdash A[\sigma]$;
- $\Gamma \vdash t : A$ implies $\Delta \vdash t[\sigma] : A[\sigma]$.

For substitutions $\sigma,\tau$ with $\Delta \vdash \sigma = \tau : \Gamma$:

- $\Gamma \vdash A = B$ implies $\Delta \vdash A[\sigma] = B[\tau]$;
- $\Gamma \vdash t = u : A$ implies $\Delta \vdash t[\sigma] = u[\tau] : A[\sigma]$.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)

## Proof depends on

- The fundamental theorems for judgements and substitutions with judgemental equality (Instance 1, Theorems 3.21 and 3.23).
- Escape from the logical relation, transitivity of reducible equality and irrelevance of validity derivations (Lemmas 3.2, 3.9 and 3.13).

## Expansion

This page becomes ready once:

- The Kripke logical relation of reducibility for λΠUN with judgemental equality as its generic equality (Instance 1 of the source), its escape lemma, transitivity of reducible equality and irrelevance of validity derivations (Lemmas 3.2, 3.9 and 3.13), the fundamental theorem and the fundamental theorem for substitutions (Theorems 3.21 and 3.23) (proof prerequisites; not yet stated)

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §2.2 after Lemma 2.7 (p. 23:9) for the context convention and §3.6, Theorem 3.31 (p. 23:22) for all four implications; proof inputs in Instance 1, Lemmas 3.2, 3.9 and 3.13 and Theorems 3.21 and 3.23.
- The authors’ accompanying Agda development, [`Definition.Typed.Consequences.Substitution`](https://mr-ohman.github.io/logrel-mltt/decofconv/Definition.Typed.Consequences.Substitution.html), `substitution`, `substitutionTerm`, `substitutionEq` and `substitutionEqTerm`, including the use of transitivity in the two equality cases.
