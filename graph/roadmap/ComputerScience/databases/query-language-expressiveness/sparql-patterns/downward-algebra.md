# The one-symbol Downward Algebra

Fix a single binary relation symbol $R$. The Downward Algebra (DA) used in the SPARQL
reductions has the grammar

$$
e ::= R \mid (e\cup e) \mid (e-e) \mid (e\circ e).
$$

For a binary relation $J$, evaluate an expression as a binary relation $e(J)$ on the same
set. Interpret $R$ as $J$, union as set union and subtraction as set difference. Composition
follows the left relation first:

$$
(e_1\circ e_2)(J)=\{(x,z)\mid \exists y,\ (x,y)\in e_1(J)\ \text{and}\ (y,z)\in e_2(J)\}.
$$

## Depends on

- [Binary relation as a set of ordered pairs](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4, pp. 412–413, between Theorem 11 and Example 12.
