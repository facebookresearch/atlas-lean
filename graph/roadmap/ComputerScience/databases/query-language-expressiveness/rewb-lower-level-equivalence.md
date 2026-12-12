# The lower-level equivalence problem for regular expressions with binding

Fix an integer $i\geq1$. The input is a regular expression with binding $e\in F_{i+1}$ over data words. The question is whether there exists an expression $f\in F_i$ such that $L(f)=L(e)$. The finite letter alphabet and variables occur in the input expression. The data language $L$ is the union over compatible initial valuations of the free variables, not the language at a single fixed valuation. The question does not require $f$ to be closed.

## Remarks

The source's claims beyond the statement above. Praveen and Srivathsan state: “Given an expression in $F_{i+1}$, checking if there exists a language equivalent expression in $F_i$ is undecidable.” (ICALP 2016, Theorem 3.4, p. 117:7.) The statement gives no lower bound on $i$; the witness $r_i$ used in its proof starts at $i=1$.

## Proof obligations for the cited result

The source reduces the [Post correspondence problem](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md) to the question above, with the answer reversed. Its construction must give an effective expression $\Delta\in E_{i+1}\subseteq F_{i+1}$ defining the [intended error language](rewb-pcp-error-language.md). The [no-solution case](rewb-pcp-no-solution.md) supplies a lower-level expression for that language. In the solution case one would have to rule out **every** equivalent $F_i$ expression, including those with free variables. The full version's Lemma A.2 assumes the candidate has no free variables in its run argument and does not supply the latter step. The quoted undecidability claim is not a consequence here of the no-solution case alone.

## Depends on

- [Regular expressions with binding, their languages and nesting levels](regular-expressions-with-binding-and-levels.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None for the definition of the decision problem.

## Informally uses

- [Undecidability of the Post correspondence problem](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [The error language of the proposed reduction](rewb-pcp-error-language.md)
- [The no-solution case and the obligation in the converse](rewb-pcp-no-solution.md)

## Sources

- M. Praveen and B. Srivathsan, [*Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity*](https://doi.org/10.4230/LIPIcs.ICALP.2016.117), ICALP 2016, LIPIcs 55, pp. 117:1–117:14; Definition 2.2 (pp. 117:3–117:4), Definition 3.1 (p. 117:5), Theorem 3.4 and proof idea (p. 117:7). [Full version](https://arxiv.org/abs/1603.00658v2), Appendix A.3, especially Lemma A.2 and the sentence concerning free variables (pp. 17–18).
