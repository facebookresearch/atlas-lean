# Reducing general-TBox ALC satisfiability to converse-PDL

Let $C$ be an ALC concept and $T$ a finite general ALC TBox. The translation $\tau$ sends a concept name to its propositional atom, $\bot$ to $\bot$, $\neg D$ to $\neg\tau(D)$, $D\sqcup E$ to $\tau(D)\lor\tau(E)$, and $\exists r.D$ to $\langle r\rangle\tau(D)$ for the atomic program named by $r$. It sends derived conjunction, truth and universal role restriction to their counterparts, in particular $\forall r.D$ to $[r]\tau(D)$ up to Boolean duality.

Let $\widehat C_T$ be the [global concept](alc-tbox-single-global-concept.md) for $T$. Choose a finite nonempty list of role names $r_1,\ldots,r_k$ containing every role occurring in $C$ or $T$. In [converse-PDL](converse-pdl.md), let $\alpha$ be the union of the $r_i$ and their converses $r_i^{-}$. Then $C$ is satisfiable with respect to $T$ if and only if the following converse-PDL formula is satisfiable:

$$
\tau(C)\land[\alpha^*]\tau(\widehat C_T).
$$

Choosing just the roles used in the input, and one role name if none is used, gives a polynomial-time many-one reduction on explicit syntax trees with encoded names.

**Proof idea.** The concept translation preserves truth at each world: atoms and falsity have the same truth sets; negation and disjunction use the same Boolean operations; and existential restriction and the atomic diamond use the same successor relation. In a model of $T$, $\widehat C_T$ holds everywhere. Conversely, take the connected component of the witness under the chosen roles and their inverses, as in the sources' connected-model argument. It is closed under each relevant role, and restriction to it preserves truth of the translated concepts. The star box makes $\widehat C_T$ true throughout that component, including at the witness by reflexivity, so the restriction models $T$ and realizes $C$.

## Depends on

- [Concept Satisfiable](../../alc-description-logic/concept-satisfiable.md)
- [TBox](../../alc-description-logic/tbox.md)
- [Converse-PDL formulas, programs and satisfaction](converse-pdl.md)
- [Possibility in PDL](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/dia.md)
- [A single global concept for an ALC TBox](alc-tbox-single-global-concept.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [ALC interpretation](../../alc-description-logic/interpretation.md)
- [Relation denoted by a PDL program](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/prog-rel.md)

## Sources

- G. De Giacomo and M. Lenzerini, “Boosting the correspondence between description logics and propositional dynamic logics”, *AAAI 1994*, pp. 205–212, <https://cdn.aaai.org/AAAI/1994/AAAI94-032.pdf>, §2 (pp. 206–207), the concept translation, and §3 (p. 208), the star box over roles and converses and the connected-model reduction, written as an unsatisfiability test for an inclusion counterexample.
- K. Schild, “A correspondence theory for terminological logics: Preliminary report”, *IJCAI 1991*, pp. 466–471, <https://ijcai.org/proceedings/1991/0070.pdf>, §3, Theorem 1 and the concept translation (p. 467), §4, Theorem 2 (p. 468), and §4.2, Lemmas 2–3 and Theorem 4 (pp. 470–471).
