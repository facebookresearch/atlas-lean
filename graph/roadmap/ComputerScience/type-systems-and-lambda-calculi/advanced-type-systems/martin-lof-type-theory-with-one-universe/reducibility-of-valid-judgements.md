# Valid judgements are reducible in λΠUN

Fix any generic equality for λΠUN, a valid context $\Gamma$ and a level $\ell\in\{0,1\}$.
For each judgement $J$ of the form $A$, $A=B$, $t:A$ or $t=u:A$, validity of $J$ in $\Gamma$ at level $\ell$ implies $\Gamma\Vdash_\ell J$ at the same level.
Here the first form means that $A$ is a type, and the last three use validity of $A$.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)
- [Generic equality for λΠUN](generic-equality.md)
- [Kripke reducibility for λΠUN](kripke-reducibility.md)
- [Validity and reducible substitutions in λΠUN](validity-and-reducible-substitutions.md)

## Proof depends on

- For a valid context $\Gamma$, $\vdash\Gamma$ holds and the identity substitution on $\Gamma$ is reducible (Lemma 3.17).
- Changing the derivation of type reducibility, even across levels, preserves reducible type equality, term membership and term equality (Lemma 3.5).

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §3.5, Corollary 3.19 and its proof (p. 23:20), with Lemma 3.5 (pp. 23:16–17) and Lemma 3.17 (p. 23:20).
