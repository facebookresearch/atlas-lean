# Three denotations separate identity from equivalence

The biconditional between an atom and its double negation is valid in SCI. The corresponding identity is not. This worked example builds a model of the three semantic clauses, not just a truth assignment to one formula.

**Predict first.** Take $U=\{0,1,2\}$, $D=\{1,2\}$, and let $c$ send true to $1$ and false to $0$. Define $n(x)=c(x\notin D)$, $i(x,y)=c(x\notin D\text{ or }y\in D)$ and $e(x,y)=c(x=y)$. Put $v(p)=2$. Before reading the tables, predict the *values* of $\neg\neg p$, $p\leftrightarrow\neg\neg p$, $p\equiv\neg\neg p$, and both fillings of $C[-]=([-]\equiv p)$. Which predictions require knowing more than whether $p$ is true?

**Check the whole model.** Columns are right arguments; entries are elements of $U$, not just marks for truth. Here are all three unary inputs and all nine pairs for each binary operation.

| $x$ | $n(x)$ | $i(x,0)$ | $i(x,1)$ | $i(x,2)$ | $e(x,0)$ | $e(x,1)$ | $e(x,2)$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 1 | 1 | 1 | 1 | 1 | 0 | 0 |
| 1 | 0 | 0 | 1 | 1 | 0 | 1 | 0 |
| 2 | 0 | 0 | 1 | 1 | 0 | 0 | 1 |

Since $c(b)\in D$ exactly when $b$ is true, these definitions verify each model clause for every input: negation designates only in row 0, implication fails only in column 0 of rows 1 and 2, and identity designates precisely on the diagonal. Outputs need not cover the whole universe; an atom can denote 2 even though no connective returns it.

**Answers.** Negating $2$ gives $0$; negating $0$ gives $1$. Both directions of the material implication have value $1$, since $i(2,1)=i(1,2)=1$. Their conjunction $\neg(A\to\neg B)$ has value $n(i(1,n(1)))=1$. But $e(2,1)=0$. Now $C[p]$ has value $e(2,2)=1$, whereas $C[\neg\neg p]$ has value $e(1,2)=0$. Replacement of equivalents can change truth in an identity context.

**Why this answers a question about all models.** In *any* SCI model, applying the negation clause twice restores membership in $D$. This proves the biconditional for every $M,v$; it does not prove $n(n(x))=x$. The single pair just exhibited refutes validity of the identity. By contrast, in the two-element model $U=\{0,1\}$, $D=\{1\}$ with the same canonical operations, each status has exactly one representative. There and only in that sense the distinction disappears: equality of statuses gives equality of denotations and $e$ has the same table as the biconditional. The syntax trees are still different.

## Depends on

- [SCI formulas and denotations](sci-denotations.md)

## Proof depends on

- [SCI formulas and denotations](sci-denotations.md)

## Sources

- Golińska-Pilarek, Huuskonen and Zawidzki, [CADE-28 (2021)](https://doi.org/10.1007/978-3-030-79876-5_3), [arXiv:2104.14697v1](https://arxiv.org/abs/2104.14697), §2, clauses (1)–(3) and Example 1 (double negation). The canonical-output tables and the context computation here are a worked variant, not the tables of Example 1.
