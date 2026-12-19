# Artale-Calvanese-Kontchakov-Zakharyaschev: complexity map of the DL-Lite family

For the DL-Lite logics with Boolean, Horn or Krom concept inclusions and number restrictions, satisfiability ranges from NLOGSPACE to NP in combined complexity, instance checking stays in AC0 in data complexity, and positive existential query answering is in AC0 or coNP-complete.

**Theorem (Artale, Calvanese, Kontchakov and Zakharyaschev, 2009).** *Basic concepts* are $B ::= \bot \mid A \mid {\ge q\, R}$ with $A$ a concept name, $R$ a role name $P$ or its inverse $P^-$, and $q \ge 1$ written in binary. In $\text{DL-Lite}^{\mathcal{N}}_{\alpha}$ the TBox consists of concept inclusions of the following forms: for $\alpha = \mathit{core}$, $B_1 \sqsubseteq B_2$ and $B_1 \sqcap B_2 \sqsubseteq \bot$; for $\mathit{krom}$, $B_1 \sqsubseteq B_2$, $B_1 \sqsubseteq \neg B_2$ and $\neg B_1 \sqsubseteq B_2$; for $\mathit{horn}$, $B_1 \sqcap \dots \sqcap B_k \sqsubseteq B$; for $\mathit{bool}$, $C_1 \sqsubseteq C_2$ with $C_1, C_2$ Boolean combinations of basic concepts. There are no role inclusions. ABoxes consist of assertions $A(a)$, $\neg A(a)$, $P(a, b)$ and $\neg P(a, b)$, and the unique name assumption is adopted for items 1 to 3.

1. (Theorems 5.6, 5.7 and 5.8) Satisfiability of knowledge bases is $\mathsf{NL}$-complete for $\text{DL-Lite}^{\mathcal{N}}_{\mathit{core}}$ and $\text{DL-Lite}^{\mathcal{N}}_{\mathit{krom}}$, $\mathsf{P}$-complete for $\text{DL-Lite}^{\mathcal{N}}_{\mathit{horn}}$, and $\mathsf{NP}$-complete for $\text{DL-Lite}^{\mathcal{N}}_{\mathit{bool}}$, in combined complexity.
2. (Corollary 6.2) In data complexity, satisfiability and instance checking are in $\mathsf{AC}^0$ for all four logics.
3. In data complexity, answering positive existential queries is in $\mathsf{AC}^0$ for $\text{DL-Lite}^{\mathcal{N}}_{\mathit{core}}$ and $\text{DL-Lite}^{\mathcal{N}}_{\mathit{horn}}$ (Theorem 7.1), whereas there are a fixed $\text{DL-Lite}_{\mathit{krom}}$ TBox and a fixed conjunctive query for which it is $\mathsf{coNP}$-hard, so it is $\mathsf{coNP}$-complete for $\text{DL-Lite}^{\mathcal{N}}_{\mathit{krom}}$ and $\text{DL-Lite}^{\mathcal{N}}_{\mathit{bool}}$; instance checking stays in $\mathsf{AC}^0$ by item 2.
4. If role inclusions and functionality (or number) restrictions are combined without restriction, as in $\text{DL-Lite}^{\mathcal{HF}}_{\mathit{core}}$, satisfiability becomes $\mathsf{EXPTIME}$-complete in combined complexity, with or without the unique name assumption (Theorem 5.10 and Corollary 5.12), and instance checking is $\mathsf{P}$-hard in data complexity (Theorem 6.7).

These logics extend the $\text{DL-Lite}_{\mathcal R}$ and $\text{DL-Lite}_{\mathcal F}$ of the rewritability theorem by Boolean, Krom and Horn inclusions and by arbitrary number restrictions.

## Expansion

Each knowledge base is translated into the one-variable fragment of first-order logic. Number restrictions do not get one constant per witness, which would be exponential for $\ge 2^m R$; instead, ${\ge q\, R}$ becomes a unary predicate $E_q R$, the axioms $E_q R(x) \to E_{q'} R(x)$ for $q > q'$ among the numbers occurring relate them, and for each role $R$ a single constant $dp_R$ stands for a generic $R$-successor whose existence is required when $E_1 R$ holds at some element; the ABox contributes, under the unique name assumption, facts $E_q R(a)$ for the number of distinct $R$-successors of $a$ it lists. The translation has polynomial size even with binary numbers, and satisfiability reduces to propositional satisfiability over the constants in the corresponding clause class (2-SAT, Horn-SAT, SAT). In data complexity the TBox is fixed and inconsistency and instance checking are expressed by first-order queries over the ABox. For positive existential queries, Horn inclusions give a canonical model and rewritability, while Krom inclusions $\neg B_1 \sqsubseteq B_2$ express disjunction and encode a $\mathsf{coNP}$-hard problem with a fixed TBox and query. In item 4, the interaction of role inclusions with functionality lets a polynomial-space alternating computation be encoded.

Key unstated prerequisites needed before this node is ready for formalization:

- Syntax and semantics of the $\text{DL-Lite}^{\mathcal{N}}_{\alpha}$ logics under the unique name assumption.
- The embedding into the one-variable first-order fragment and its satisfiability-preservation.
- Canonical models for Horn DL-Lite and the $\mathsf{coNP}$-hardness reduction for Krom inclusions.

## Depends on

- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [Calvanese-De Giacomo-Lembo-Lenzerini-Rosati: DL-Lite query answering is first-order rewritable](calvanese-et-al-dl-lite-rewritability.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Sources

- A. Artale, D. Calvanese, R. Kontchakov and M. Zakharyaschev, "The DL-Lite family and relations", Journal of Artificial Intelligence Research 36 (2009), pp. 1–69, [doi:10.1613/jair.2820](https://doi.org/10.1613/jair.2820) (Table 2, with Theorems 5.6, 5.7, 5.8, 5.10 and 5.13, Corollary 6.2, Theorem 6.7 and Theorem 7.1).
