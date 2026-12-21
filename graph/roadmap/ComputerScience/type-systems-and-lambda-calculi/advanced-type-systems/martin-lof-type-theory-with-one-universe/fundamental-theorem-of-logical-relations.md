# The fundamental theorem of logical relations for λΠUN

For any generic equality for λΠUN, $\vdash\Gamma$ implies that $\Gamma$ is valid.
For each derivable judgement below there is a level $\ell\in\{0,1\}$ at which all the indicated conclusions are valid in $\Gamma$:

- $\Gamma\vdash A$: the type $A$.
- $\Gamma\vdash A=B$: both types $A,B$ and their equality.
- $\Gamma\vdash t:A$: the type $A$ and the term $t$ at $A$.
- $\Gamma\vdash t=u:A$: the type $A$, both terms at $A$ and their equality at $A$.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)
- [Generic equality for λΠUN](generic-equality.md)
- [Kripke reducibility for λΠUN](kripke-reducibility.md)
- [Validity and reducible substitutions in λΠUN](validity-and-reducible-substitutions.md)

## Proof depends on

- [Typed weak head reduction in λΠUN](typed-weak-head-reduction-in-lambda-pi-u-n.md): reduction and conversion in the supporting lemmas.
- The reducibility and substitution lemmas listed below.

## Expansion

- Separate reflexivity and escape from reducibility to typing and generic equality (§3.3, Lemmas 3.1–3.2).
- State the shape comparison for type reducibility derivations and the resulting irrelevance of the derivation (§3.3, Lemmas 3.3–3.5).
- Record weakening, conversion, symmetry and transitivity for reducibility (§3.3, Lemmas 3.6–3.9).
- State the rules for reducible neutrals, weak head expansion and application (§3.3, Lemmas 3.10–3.12).
- Separate irrelevance for validity, weakening and lifting of reducible substitutions, reflexivity of substitution equality and the single-substitution lemma (§3.5, Lemmas 3.13, 3.15, 3.16, 3.18 and 3.20).
- Prove that each inference rule of λΠUN preserves validity (the induction cases of the proof), including the rules for $\Pi$-types, variables, $\lambda$-abstraction, $\eta$-equality, application and $\mathsf{natrec}$ and their congruence rules (§3.5, proof of Theorem 3.21, p. 23:21).

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §3.2 (levels and the convention for equality with both endpoints, pp. 23:12–13), §§3.3–3.5 (Lemmas 3.1–3.18 and 3.20, pp. 23:16–20) and §3.5, Theorem 3.21 (p. 23:21).
- The authors’ [Agda development linked from Theorem 3.21](https://mr-ohman.github.io/logrel-mltt/decofconv/Definition.LogicalRelation.Fundamental.html), `valid`, `fundamental`, `fundamentalEq`, `fundamentalTerm` and `fundamentalTermEq`, gives the cases at level 1.
