# Segerberg derivability for PDL

Syntactically, a derivation uses only the rules and schemata below. Fix two countably infinite
sets of symbols, one for propositional atoms and one for atomic program labels. On the
PDL syntax with primitive box, implication and falsity, write $\vdash_S \varphi$ for membership
in the least set of formulas containing all substitution instances of classical propositional
tautologies and the following schemas:

- $[\alpha](\varphi \to \psi) \to ([\alpha]\varphi \to [\alpha]\psi)$;
- $[\alpha](\varphi \wedge \psi) \leftrightarrow ([\alpha]\varphi \wedge [\alpha]\psi)$;
- $[\alpha \cup \beta]\varphi \leftrightarrow ([\alpha]\varphi \wedge [\beta]\varphi)$;
- $[\alpha;\beta]\varphi \leftrightarrow [\alpha][\beta]\varphi$;
- $[\psi?]\varphi \leftrightarrow (\psi \to \varphi)$;
- $[\alpha^*]\varphi \leftrightarrow (\varphi \wedge [\alpha][\alpha^*]\varphi)$;
- $(\varphi \wedge [\alpha^*](\varphi \to [\alpha]\varphi)) \to [\alpha^*]\varphi$.

The set is closed under modus ponens (from $\varphi$ and $\varphi \to \psi$, infer $\psi$)
and generalization (from $\varphi$, infer $[\alpha]\varphi$). Here $\alpha,\beta$ range over
all programs and $\varphi,\psi$ over all formulas; Boolean connectives other than implication
and falsity are classical abbreviations. Generalization is a rule of theoremhood, not a rule
for an assumption true only at the current world.

## Depends on

- [PDL formulas](propositional-dynamic-logic-pdl/formula.md)
- [PDL programs](propositional-dynamic-logic-pdl/program.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, [*Dynamic Logic*](https://direct.mit.edu/books/book/1973/chapter/53894/Propositional-Dynamic-Logic), MIT Press, 2000, Axiom System 5.5, pp. 173–174 (without the additional schemata for converse).
- Cornell CS 6861, [Handout B, *Propositional Dynamic Logic*](https://www.cs.cornell.edu/courses/cs6861/2024sp/Handouts/PDL.pdf), April 6, 2024, §2, pp. 4–5 (diamond presentation), and Theorem 3(ii)–(viii), (xiii), pp. 5–6 (box forms and full iteration unfolding by duality).
