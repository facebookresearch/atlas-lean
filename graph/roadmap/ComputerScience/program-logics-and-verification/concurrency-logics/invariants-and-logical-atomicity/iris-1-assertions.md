# Assertions in Iris 1.0

Iris 1.0 takes the programming language as a parameter. Its higher-order separation logic has types for program expressions $\mathrm{Exp}$, values $\mathrm{Val}$ and assertions $\mathrm{Prop}$, as well as the unit type, products and function types.

For assertions $P,Q$, the language distinguishes ordinary conjunction $P\land Q$ from separating conjunction $P\ast Q$, and implication $P\Rightarrow Q$ from separating implication $P\mathrel{-\!\ast}Q$. Quantifiers $\forall x:\Sigma$ and $\exists x:\Sigma$ bind a variable of logical type $\Sigma$. In particular, predicates can be arguments of a specification.

The *always* modality $\square P$ asserts $P$ without claiming ownership. The *later* modality $\triangleright P$ places $P$ one step into the future. In a judgement $\Gamma\mid\Theta\vdash P$, the assumptions $\Theta$ entail $P$ for every assignment to the variables in $\Gamma$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Separate the typed assertion language from its interpretation. The model outlined in §6 indexes assertions by worlds recording allocated invariants. An expansion should give the resource and world structure and the interpretation of the connectives, including always and later, from a source specifying the Iris 1.0 model.

## Sources

- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://iris-project.org/pdfs/2015-popl-iris1-final.pdf), POPL 2015, authors’ copy, §2, pp. 3-4 (types, terms, entailment and always), §4, p. 7 (later), §6, p. 9 (worlds), and §7.1, Figure 13 (predicate quantifiers).
