# Concepts of branching-time ALC and EL

A $\mathrm{CTL}_{\mathcal{ALC}}$ concept is built from countably many concept names $A$ and role names $r$. The role names are partitioned into countably infinite sets of rigid and local names. The constructors combine [ALC concepts](../../alc-description-logic/concept.md) with the existential constructors of [CTL](../../../temporal-logic/computation-tree-logic/formula.md):

$$
C ::= \top \mid A \mid \neg C \mid C\sqcap D \mid \exists r.C
  \mid \mathsf{EX}\,C \mid \mathsf{EG}\,C \mid \mathsf E[C\,\mathsf U\,D].
$$

As in ALC, $\bot=\neg\top$, disjunction is the Boolean dual of conjunction, and $\forall r.C=\neg\exists r.\neg C$. In the notation of the CTL pages, the paper's $\mathsf E\Diamond$, $\mathsf A\Box$ and $\mathsf A\Diamond$ are $\mathsf{EF}\,C=\mathsf E[\top\,\mathsf U\,C]$, $\mathsf{AG}\,C=\neg\mathsf{EF}\,\neg C$ and $\mathsf{AF}\,C=\neg\mathsf{EG}\,\neg C$, respectively. The source uses existential until as primitive; unlike the linked CTL grammar, it treats universal until as an abbreviation. The strict versions (superscript $<$) of existential until and $\mathsf{EG}$ apply $\mathsf{EX}$ before the non-strict operator. Thus $\mathsf{EF}^{<}\,C=\mathsf{EX}\,\mathsf{EF}\,C$ and $\mathsf{AG}^{<}\,C=\neg\mathsf{EF}^{<}\,\neg C$.

A displayed superscript on a logic lists the only temporal constructors of that fragment; in particular, it can list an operator that is an abbreviation in full $\mathrm{CTL}_{\mathcal{ALC}}$. In the fragments of $\mathrm{CTL}_{\mathcal{EL}}$, the non-temporal constructors are just names, $\top$, conjunction and existential role restriction. Each selected temporal operator is treated as a primitive of its fragment, with its CTL meaning; no negation, disjunction or universal role restriction is available.

## Depends on

- [ALC concepts](../../alc-description-logic/concept.md)
- [CTL formulas](../../../temporal-logic/computation-tree-logic/formula.md)
- [Exists finally](../../../temporal-logic/computation-tree-logic/exists-finally.md)
- [The CTL operator AG](../../../temporal-logic/computation-tree-logic/forall-globally.md)
- [For all finally](../../../temporal-logic/computation-tree-logic/forall-finally.md)

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” *KR 2014*, AAAI Press, [author copy](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), PDF pp. 2–3 (§2, grammar, abbreviations, strict operators and fragment notation) and pp. 4–5 (§4 and §4.1, the EL restriction and primitive temporal operators).
