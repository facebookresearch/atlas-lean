# Reducing general-TBox ALC satisfiability to PDL

Let $C$ be an ALC concept and $T$ a finite general ALC TBox. The translation $\tau$ sends a concept name to its propositional atom, $\bot$ to $\bot$, $\neg D$ to $\neg\tau(D)$, $D\sqcup E$ to $\tau(D)\lor\tau(E)$, and $\exists r.D$ to $\langle r\rangle\tau(D)$ for the atomic program named by $r$. It therefore sends derived conjunction, truth and universal role restriction to their counterparts, in particular $\forall r.D$ to $[r]\tau(D)$ up to Boolean duality. These are [PDL formulas](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/formula.md) with $\top$, negation, conjunction, disjunction and diamonds used as abbreviations over falsity, implication and boxes.

Let $\widehat C_T$ be the [global concept](alc-tbox-single-global-concept.md) for $T$. If $r_1,\ldots,r_k$ are the distinct roles occurring in $C$ or $T$, let $\alpha=r_1\cup\cdots\cup r_k$; for $k=0$ take $\alpha=\top?$, the identity test. Then $C$ is satisfiable with respect to $T$ if and only if the following PDL formula is satisfiable:

$$
\tau(C)\land[\alpha^*]\tau(\widehat C_T).
$$

With explicit syntax trees and finite encodings of the names, this is a polynomial-time many-one reduction.

**Proof idea.** In the cases for an atom, falsity, negation, disjunction and existential restriction, the PDL model on the same domain, with the same atomic predicates and relations, uses the same truth sets, Boolean operations and successor relation as the ALC interpretation. Thus induction gives the truth-preserving concept translation. In the forward direction $\widehat C_T$ holds everywhere. Conversely, keep only the worlds reachable from the witness along the roles used in the input, including the witness by zero iterations. These worlds are closed under every role used by $C$ and $T$, so the same induction gives unchanged truth for the translated concepts on the restriction. Every remaining world satisfies $\tau(\widehat C_T)$ by the star box, giving an ALC model of $T$ with a witness for $C$. The translation does not unfold the inclusions or the program star.

## Depends on

- [Concept Satisfiable](../alc-description-logic/concept-satisfiable.md)
- [TBox](../alc-description-logic/tbox.md)
- [PDL formulas](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/formula.md)
- [PDL programs](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/program.md)
- [Satisfaction of PDL formulas](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/sat.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [A single global concept for an ALC TBox](alc-tbox-single-global-concept.md)

## Proof depends on

- [ALC interpretation](../alc-description-logic/interpretation.md)
- [Relation denoted by a PDL program](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/prog-rel.md)
- [Possibility in PDL](../propositional-dynamic-logic/propositional-dynamic-logic-pdl/dia.md)

## Sources

- K. Schild, “A correspondence theory for terminological logics: Preliminary report”, *IJCAI 1991*, pp. 466–471, <https://ijcai.org/proceedings/1991/0070.pdf>, §3, Theorem 1 and the concept translation preceding it (p. 467), and §4, the interpretation of the program operations (pp. 468–469).
- G. De Giacomo and M. Lenzerini, “Boosting the correspondence between description logics and propositional dynamic logics”, *AAAI 1994*, pp. 205–212, <https://cdn.aaai.org/AAAI/1994/AAAI94-032.pdf>, §§2–4 (pp. 206–208), the concept translation and the use of a star box and connected models to enforce inclusions. Their translation includes converse for a language with inverse roles; here only forward atomic roles and their forward reachability are needed.
