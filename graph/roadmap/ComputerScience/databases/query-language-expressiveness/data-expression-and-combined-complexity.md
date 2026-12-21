# Data, expression and combined complexity

These three measures say which part of the input of query evaluation is allowed to grow.

**Evaluation problems.** For a query language $L$ (such as first-order queries over relational databases,
under the active-domain semantics, with constants), the evaluation problem $L$-Evaluation takes a query $q$
of $L$, a database $D$ and a tuple $\bar a$ of constants, and asks whether $\bar a \in q(D)$. For a fixed
query $q$, the problem $q$-Evaluation takes only $D$ and $\bar a$ and asks the same question. All inputs are
written as words over a finite alphabet, and complexity is measured in the length of the whole input.

**The three measures.** Let $\mathcal C$ be a complexity class.

- *Combined complexity* is the complexity of $L$-Evaluation itself, with $q$, $D$ and $\bar a$ all part of
  the input.
- *Data complexity.* $L$-Evaluation is in $\mathcal C$ in data complexity if $q$-Evaluation is in
  $\mathcal C$ for every query $q$ of $L$; it is $\mathcal C$-hard in data complexity if $q$-Evaluation is
  $\mathcal C$-hard for some query $q$ of $L$; and it is $\mathcal C$-complete in data complexity if both
  hold.
- *Expression complexity* fixes the database instead: $L$-Evaluation is in $\mathcal C$ in expression
  complexity if, for every fixed database $D$, deciding $\bar a \in q(D)$ from the query $q$ and the tuple
  $\bar a$ is in $\mathcal C$; it is $\mathcal C$-hard in expression complexity if this problem is
  $\mathcal C$-hard for some fixed $D$; and $\mathcal C$-complete if both hold.

Hardness for NP and for PSPACE is under polynomial-time many-one reductions, and hardness for PTIME is
under logarithmic-space reductions.

**The same measures for a logic on finite structures.** For a logic $L$ on finite structures over a finite
relational vocabulary $\sigma = \{R_1, \dots, R_p\}$ (a constant can be replaced by a unary relation holding
it), a structure $\mathcal A$ with universe $A$ of $n$ elements is encoded, after choosing an order
$a_1 < \dots < a_n$ of $A$, by the bit string

$$
\mathrm{enc}(\mathcal A) = 0^n 1 \cdot \mathrm{enc}(R_1^{\mathcal A}) \cdots \mathrm{enc}(R_p^{\mathcal A}),
$$

where, for a $k$-ary relation symbol $R$, $\mathrm{enc}(R^{\mathcal A})$ has $n^k$ bits and its $j$-th bit is
$1$ exactly when the $j$-th $k$-tuple over $A$, in lexicographic order, lies in $R^{\mathcal A}$. Its length
is

$$
\lVert \mathcal A \rVert = (n + 1) + \sum_{i=1}^{p} n^{\operatorname{arity}(R_i)} \ge 1 .
$$

A formula $\Phi$ is written as a string $\mathrm{enc}(\Phi)$ by a fixed natural encoding (for instance its
syntax tree), of length $\lVert \Phi \rVert$. Then the data complexity of $L$ is in $\mathcal C$ if, for every
sentence $\Phi$ of $L$, the language $\{\mathrm{enc}(\mathcal A) \mid \mathcal A \models \Phi\}$ is in
$\mathcal C$; the expression complexity of $L$ is in $\mathcal C$ if, for every finite structure
$\mathcal A$, the language $\{\mathrm{enc}(\Phi) \mid \mathcal A \models \Phi\}$ is in $\mathcal C$; and the
combined complexity of $L$ is in $\mathcal C$ if the language
$\{(\mathrm{enc}(\mathcal A), \mathrm{enc}(\Phi)) \mid \mathcal A \models \Phi\}$ is in $\mathcal C$. The data
(expression) complexity is $\mathcal C$-hard if the language is $\mathcal C$-hard for some sentence
$\Phi$ (some structure $\mathcal A$), the combined complexity is $\mathcal C$-hard if its language is, and
$\mathcal C$-complete means both in $\mathcal C$ and $\mathcal C$-hard. For a query defined by a formula
$\varphi(x_1, \dots, x_m)$ with free variables, the data complexity is that of the language of pairs
$(\mathrm{enc}(\mathcal A), \mathrm{enc}(\{\bar a\}))$ with $\bar a$ in the answer of the query on
$\mathcal A$.

## Depends on

- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)
- [Logics on finite structures as query languages](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/logics-on-finite-structures-as-query-languages.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [Log-space many-one reductions](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Chapter 2, the problems $L$-Evaluation and $q$-Evaluation and Definition 2.6 (pp. 16–17), Definition 3.3 and the active-domain semantics (pp. 27–28), and Appendix B, hardness and completeness (p. 612).
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author's copy), Section 6.1, encodings (6.1) and (6.2) and Definition 6.1, with the extension to formulas with free variables (pp. 87–89). <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition), Section 2.2, completeness and reductions (pp. 18–19), Section 16.2, data and expression complexity of queries (p. 422), and Exercise 17.28(a), expression complexity of the relational calculus (p. 463). <http://webdam.inria.fr/Alice/pdfs/all.pdf>
