# Equivalence to a lower nesting level of regular expressions with binding is undecidable

No algorithm decides whether a regular expression with binding, of nesting level $i + 1$, has an expression of level $i$ with the same language of data words, so how deeply iterated bindings must nest to define a data language cannot be computed from an expression.

**Theorem (Praveen and Srivathsan).** Fix a level $i \ge 1$ and a countably infinite set $D$ of data values. The following problem is [undecidable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). Input: a finite set $\Sigma$ of letters, which are natural numbers, and a [regular expression with binding](regular-expressions-with-binding-and-levels.md) $e$ of level $F_{i+1}$ over $\Sigma$, whose variables are natural numbers; the input is coded by a natural number through a standard coding of such pairs whose decoding is primitive recursive. Question: is there an expression $f$ of level $F_i$ over $\Sigma$ with $L(f) = L(e)$, for $L$ the [language](language-of-a-regular-expression-with-binding.md) of an expression with data values in $D$?

## Expansion

A good expansion adds a page for the reduction from the [Post correspondence problem](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md): a computable map sending each instance to an expression of level $F_{i+1}$ that has an equivalent expression of level $F_i$ exactly when the instance has no solution, with both directions of this equivalence, which the refereed version only outlines (proof idea of Theorem 3.4, §3, p. 117:7).

## Remarks

The source's claims beyond the statement above. For its separating expressions $r_i$ (Definition 3.1), the source states that a fixed number of letters and variables would suffice (§3, p. 117:5). The source states this without proof. Universality of these expressions is undecidable, which the source credits to Neven, Schwentick and Vianu and to Kostylev, Reutter and Vrgoč (§1, p. 117:2). The source cites this without proof.

## Depends on

- [Regular expressions with binding and nesting levels](regular-expressions-with-binding-and-levels.md)
- [Language of a regular expression with binding](language-of-a-regular-expression-with-binding.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mismatch lemma for regular expressions with binding of level E_i](mismatch-lemma-for-rewbs-of-level-e-i.md): for the case of an instance with a solution.
- [The Post correspondence problem is undecidable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- M. Praveen and B. Srivathsan, *Nesting depth of operators in graph database queries: expressiveness vs. evaluation complexity*, in *43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016)*, Leibniz International Proceedings in Informatics 55, pp. 117:1–117:14, 2016, doi:10.4230/LIPIcs.ICALP.2016.117: data values from a countably infinite set (§2, p. 117:3); Definition 3.1 and the remark before it on letters and variables (§3, p. 117:5); Theorem 3.4 and its proof idea (§3, p. 117:7); the citations on universality (§1, p. 117:2). Conventions: the source states the theorem for a level $i$ without a lower bound, and its proof idea uses its expression $r_i$, which it defines for $i \ge 1$ (Definition 3.1, p. 117:5); so the case $i \ge 1$ is the one the proof idea covers. <https://doi.org/10.4230/LIPIcs.ICALP.2016.117>
