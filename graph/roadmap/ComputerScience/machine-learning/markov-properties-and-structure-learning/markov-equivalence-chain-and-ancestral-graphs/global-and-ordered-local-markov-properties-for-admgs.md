# Equivalence of global and ordered local Markov properties for acyclic directed mixed graphs

For acyclic directed mixed graphs the global m-separation Markov property is equivalent to an ordered local property: each vertex is independent of the rest of any ancestral set given its Markov blanket there.

**Theorem (ordered local Markov property).** Let $G$ be an acyclic directed mixed graph on a finite set $V$ with a topological order $<$ of its directed part, and let $P$ be a law of $(X_v)_{v\in V}$. For an ancestral set $A$ and $v\in A$ maximal in $A$ under $<$, let $\operatorname{mb}(v,A)$ be the parents of the district (c-component) of $v$ in $G_A$ together with that district, minus $v$. Then $P$ satisfies the global Markov property ($C$ m-separates $A'$ from $B$ implies $X_{A'}\perp\!\!\!\perp X_B\mid X_C$) if and only if for every ancestral $A$ and every $<$-maximal $v\in A$,

$$
X_v\perp\!\!\!\perp X_{A\setminus(\operatorname{mb}(v,A)\cup\{v\})}\mid X_{\operatorname{mb}(v,A)} .
$$

## Expansion

The direction from global to local holds because $\operatorname{mb}(v,A)$ m-separates $v$ from the rest of $A$ in $G_A$. The converse proceeds by induction on ancestral sets, combining the local statements with the semigraphoid axioms to derive every m-separation statement. A good expansion adds pages for districts, ancestral sets in mixed graphs, Markov blankets in ADMGs and the inductive semigraphoid derivation.

## Depends on

- [Acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/admg.md)
- [C-components of an acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/c-components.md)
- [The global Markov property](../../probabilistic-graphical-models/bayesian-networks/cond-indep-of-d-separated.md)

## Proof depends on

- [Acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/admg.md)
- [C-components of an acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/c-components.md)
- [Decomposition](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/cond-indep-decomp.md)
- [Weak union](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/cond-indep-weak-union.md)

## Sources

- T. Richardson, *Markov properties for acyclic directed mixed graphs*, Scandinavian Journal of Statistics 30(1):145-157, 2003. Section 3 (ordered local Markov property and equivalence theorem). <https://doi.org/10.1111/1467-9469.00323>
