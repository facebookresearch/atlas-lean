# A λ-term testing membership in an unsecured tree

Fix a lightface $\Pi^1_1$ predicate in recursive normal form, an input $n$, and its tree $T_n$ of unsecured
sequences. There is a closed λ-term $C$ such that, for every sequence code $s$ represented by its Church
numeral $\underline s$,

$$
C\,\underline s =_\omega
\begin{cases}
K^* & s\in T_n,\\
\Omega & s\notin T_n,
\end{cases}
\qquad K^*=\lambda a b.b.
$$

The choice of the test is effective in $n$. A Church numeral $\underline k$ represents $k$ by $\lambda f x.f^k x$.

## Depends on

- [Representing a Π¹₁ predicate by its unsecured trees](unsecured-tree-representation.md)
- [Equality in the sensible λ-theory Hω](closed-term-equality.md)

## Proof depends on

- [λ-definable functions are exactly the partial recursive functions](../../../../../TheoryOfComputation/equivalence-of-models/counter-and-combinator-models/lambda-definable-functions-are-exactly-the.md)

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), Lemma 8.2 and the uniformity paragraph following it, p. 13.
- B. Intrigila, G. Manzonetto and A. Polonsky, “Degrees of Extensionality in the Theory of Böhm Trees and Sallé’s Conjecture”, *Logical Methods in Computer Science* 15(1:6) (2019), [published text (arXiv:1802.07320v3)](https://arxiv.org/pdf/1802.07320v3), §1.3 (Church numerals).
