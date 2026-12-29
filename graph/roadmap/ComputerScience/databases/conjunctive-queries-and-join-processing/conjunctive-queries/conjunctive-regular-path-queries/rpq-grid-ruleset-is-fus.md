# The regular path query grid ruleset is a finite unification set

The ruleset $\mathcal R_{\mathrm{grid}}$ is a finite unification set. That is, for every union of conjunctive queries $U(\bar v)$ over its signature there is a union of conjunctive queries $U'(\bar v)$ over the same signature, with the same free variables, such that for every finite database $D$ over that signature and every tuple $\bar c$ of its constants of length $|\bar v|$,

$$
\operatorname{Ch}(D,\mathcal R_{\mathrm{grid}})\models U(\bar c)
\quad\Longleftrightarrow\quad D\models U'(\bar c).
$$

Here $\operatorname{Ch}$ denotes the Skolem chase, and a union of conjunctive queries is a finite disjunction of existentially quantified conjunctions of atoms with a common tuple of free variables.

## Depends on

- [The fixed grid ruleset for the regular path query reduction](rpq-grid-ruleset.md)
- [Regular path query entailment under existential rules](regular-path-queries-under-existential-rules.md)

## Proof depends on

None.

## Sources

- Piotr Ostropolski-Nalewaja and Sebastian Rudolph, "The Sticky Path to Expressive Querying: Decidability of Navigational Queries under Existential Rules", KR 2024, doi:10.24963/kr.2024/54; arXiv:2407.14384v1, Section 3.1, Observation 9, p. 8; Sections 2.2–2.3 for the rewriting and stickiness facts used there.
