# Data, expression, and combined model-checking complexity

Fix a logic $L$ with a satisfaction relation $\mathcal A\models\Phi$ between finite structures and sentences, and a finite relational vocabulary $\sigma=(R_1,\ldots,R_p)$ of distinct symbols with respective positive arities $r_1,\ldots,r_p$. For a $\sigma$-structure $\mathcal A$ with a nonempty universe enumerated as $a_1,\ldots,a_n$, let $b_i$ contain one bit for each $r_i$-tuple in lexicographic order induced by this enumeration, with bit $1$ exactly for tuples in $R_i^{\mathcal A}$. Write $e(\mathcal A)=0^n1b_1\cdots b_p$, where $0^n$ denotes $n$ zero bits. Encode each $L$-sentence $\Phi$ over $\sigma$ by a nonempty binary string $e(\Phi)$ using an injective serialization of its explicit labeled syntax tree. Measure tree size by the number of nodes plus the total written length of their labels, including variable names. Require the code length and tree size to be polynomially bounded in one another, and require encoding and decoding of trees to take polynomial time in their respective input lengths, with malformed tree codes rejected. Encode pairs by separating the two strings with a delimiter. For a fixed sentence $\Phi$, its data language consists of the strings $e(\mathcal A)$ for which $\mathcal A\models\Phi$; this language does not depend on the choice of sentence encoding. For a fixed structure $\mathcal A$, its expression language consists of the strings $e(\Phi)$ for which $\mathcal A\models\Phi$. The combined language consists of the encoded pairs $(e(\mathcal A),e(\Phi))$ for which $\mathcal A\models\Phi$. Data or expression complexity is in a class $\mathcal K$ if every corresponding fixed-input language is in $\mathcal K$; combined complexity is in $\mathcal K$ if the combined language is in $\mathcal K$. The two component sizes are the lengths of their encodings, both at least $1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Leonid Libkin, Elements of Finite Model Theory, Springer (2004), author's copy dated 7 February 2012, Section 6.1, Definition 6.1 and equations (6.1)–(6.2), pp. 87–89.
