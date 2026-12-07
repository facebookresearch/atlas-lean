# The continuum hypothesis in a model

Let $M=(D,E)$ be a set-sized model of ZFC in the language of membership. Then $M\models\mathrm{CH}$ if and only if some $b\in D$ is, **according to $M$**, a bijection from its least uncountable ordinal onto its power set of its natural numbers. In particular, the quantified bijection is an element of $D$, equality is equality in the structure, and membership in the defining formula is interpreted by $E$. The model need not be transitive, well-founded, or countable.

For a transitive set model with actual membership, the target of this internal bijection is $\mathcal P(\omega)\cap M$ and the source is $\omega_1^M$. Neither the power set nor the least uncountable ordinal may be replaced by its ambient counterpart without an additional argument.

## Depends on

- [CH as a first-order sentence](ch-and-gch-sentences.md)
- [ZFC in the first-order language of membership](zfc-axioms.md)

## Proof depends on

- [CH as a first-order sentence](ch-and-gch-sentences.md): expand the defined symbols and apply the existential and atomic satisfaction clauses to this sentence.

## Expansion

The required semantic input is satisfaction of a closed membership-language formula in an arbitrary structure $(D,E)$ (Koepke, Definition 16). The [internal truth predicate for a set with actual membership](../transitive-models-and-absoluteness/codes-of-formulas-and-satisfaction.md) is a special case, not a substitute for this prerequisite. Use the general first-order semantics, for example [sentence realization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L627 "FirstOrder.Language.Sentence.Realize"), rather than adding transitivity or well-foundedness as a hypothesis.

## Sources

- P. Koepke, [*Models of Set Theory I*](https://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf), §4, Definition 16 (satisfaction for arbitrary membership structures) and Lemma 17 (agreement with relativization for the membership structure on a nonempty set); §14 (model-relative power sets and $\omega_1$).
- A. Miquel, [*An Introduction to Forcing*, ch. 1](https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf), Proposition 1.16 (defined symbols), Corollary 1.36 and Proposition 1.38 (natural numbers and power sets of a transitive model).
