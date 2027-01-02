# Inputs to two-counter session judgements

An input consists of a finite system of two-counter session equations and one closed identifier $T=X\langle n,m\rangle$ for formation, or two such identifiers $T,U$ for comparison. The two roots may coincide. Each counter is a natural number, including zero. The questions are respectively $T\ \mathsf{type}_2$, $T\simeq_2 U$ and $T\perp_2 U$ in that system. The syntax check does not require any of these judgements or even contractiveness.

Use the following coding convention for the finite syntax. A bit string $w$ has natural-number code given by the binary numeral $1w$; zero is invalid. Within $w$, encode each natural number $k$ by $1^k0$, concatenate fields in the stated order, and prefix each list by its length. Use the following fields:

- The number $r$ of identifier names, the list of equations, then the required root or roots. Names are indices below $r$; labels are natural numbers. A root is the triple of name and two counter values.
- An equation consists of a name, two patterns and a right-hand expression. Pattern tags $0,1,2$ denote zero, successor of a variable and a bare variable, respectively. The variable is indexed by its argument position. Only bound variables may occur on the right. Patterns for a given name must not overlap; they need not cover all pairs.
- In expressions, tags $0,1,2,3,4,5$ denote termination, input, output, external choice, internal choice and identifier application, respectively. Termination has no fields. A message carries the payload expression then the continuation; a choice carries a list, possibly empty, of distinct labels paired with their branch expressions. An application carries a name and two terms. Term tags $0,1,2,3$ denote zero, successor followed by its subterm, the first variable and the second variable, respectively.

Reject malformed codes, including out-of-range indices, missing fields and trailing bits. A syntactically valid application with no matching equation is not a parsing error: it cannot unfold.

## Depends on

- [Two-counter session types](../two-counter-session-types.md)

## Proof depends on

None.

## Sources

- Simon J. Gay, Diogo Poças and Vasco T. Vasconcelos, [*The Different Shades of Infinite Session Types*](https://doi.org/10.1007/978-3-030-99253-8_18), FoSSaCS 2022, published chapter, Example 6, p. 349, §2, Figs. 1–3 and the two-counter case, pp. 351–354, and Theorem 4, p. 363, for the syntax and judgements. The bit representation above fixes notation for their finite inputs, not a coding specified by the authors.
