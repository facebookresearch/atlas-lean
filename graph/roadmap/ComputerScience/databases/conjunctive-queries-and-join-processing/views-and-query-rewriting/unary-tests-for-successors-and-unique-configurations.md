# Unary tests for successors and unique configurations

Write $S,Z,L,C$ for the successor, zero, last and configuration relations of the counter-machine vocabulary, and $P_q$ for the predicate of control label $q$. Each bracket $[B]_x$ denotes a unary view with body $B$ and output $x$, with every other variable existentially quantified. Use a unary relation itself as shorthand for its identity view. For views $U,V$ write $U\subseteq V$ for $\forall x\,(U(x)\to V(x))$, also allowing Boolean combinations on either side. Emptiness means $\neg\exists x\,U(x)$.

The following tests together are equivalent to conditions 1 to 3, 8 and 9 on any structure.

- Require the views $[S(x,x)]_x$, $[S(x,y)\land S(x,z)\land y\ne z]_x$ and $[S(y,x)\land S(z,x)\land y\ne z]_x$ to be empty.
- Put $I=[S(y,x)]_x$ and $O=[S(x,y)]_x$. Require $Z\cap I$ and $L\cap O$ empty, $O\subseteq Z\cup I$ and $I\subseteq O\cup L$.
- Require each $P_q$ nonempty, each $[P_q(x)\land P_q(y)\land x\ne y]_x$ empty and $P_q\cap P_r$ empty for distinct labels $q,r$.
- For each $j=1,2,3$ require the following view to be empty, with $\bar a$ and $\bar b$ triples of variables:

$$
[C(x,\bar a)\land C(x,\bar b)\land a_j\ne b_j]_x.
$$

## Depends on

- [The unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md)
- [First-order queries over unary conjunctive views](first-order-unary-conjunctive-view-queries.md)
- [Conjunctive queries with inequalities](../conjunctive-queries/conjunctive-queries-with-inequalities.md)

## Proof depends on

None.

## Expansion

Check each forbidden pair of tuples against its unary witness. An element of neither $I$ nor $O$ need not be a zero or a last element.

## Sources

Derived here from the nine local conditions. For the reduction see James Bailey, Guozhu Dong and Anthony Widjaja To, *Logical Queries over Views: Decidability and Expressiveness*, arXiv:0803.2559v1, §5, proof of Theorem 5.1.
