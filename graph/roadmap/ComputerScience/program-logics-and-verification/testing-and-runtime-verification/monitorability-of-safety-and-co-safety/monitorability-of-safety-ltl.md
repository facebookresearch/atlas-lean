# Monitorability of safety and co-safety formulas in LTL

Let $A$ be a finite set of atoms, possibly empty, and let $\varphi$ be a formula
of linear temporal logic (LTL) over $A$. Each letter in $\Sigma = 2^A$ gives
exactly the atoms true there. Write $L(\varphi)$ for the set of infinite words
over $\Sigma$ satisfying $\varphi$ at position zero.

Suppose $\varphi$ is a safety or co-safety property, meaning that $L(\varphi)$
is a safety or co-safety language, respectively. Then $\varphi$ is monitorable
under the three-valued semantics: for every finite word $u$ there exists a
finite word $v$ such that $uv$ has verdict $\top$ or $\bot$ for $\varphi$.
These are the verdicts on good and bad prefixes of $L(\varphi)$, respectively.
The quantifiers over finite words include the empty word.

## Depends on

- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Language of an LTL formula](../../../../Logic/temporal-logic/linear-temporal-logic/language.md)
- [Three-valued semantics of LTL on finite prefixes](../three-valued-semantics-of-ltl-on-finite-prefixes.md)
- [Good and bad prefixes of infinite words](good-and-bad-prefixes.md)
- [Safety and co-safety languages](safety-and-co-safety-languages.md)

## Proof depends on

- [Monitorability of safety and co-safety languages](monitorability-of-safety-languages.md)

## Sources

- A. Bauer, M. Leucker and C. Schallhart, "Runtime verification for LTL and TLTL", *ACM Transactions on Software Engineering and Methodology* 20(4), Article 14, 2011, [author copy](https://www.pspace.org/a/publications/tosem-rv.pdf), §§2.1-2.2, Definitions 2.1, 2.2 and 2.4, pp. 9-11, and §§3.1-3.2, Remark 3.2, Definitions 3.3-3.6 and Remark 3.7, pp. 19-21.
