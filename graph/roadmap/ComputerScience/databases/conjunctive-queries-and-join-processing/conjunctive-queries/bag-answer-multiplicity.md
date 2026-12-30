# Answer multiplicity of a conjunctive query on a bag database

Over a finite relational schema, write a conjunctive query without inequalities as $Q(\bar h)\mathrel{:-} A_1,\ldots,A_m$. Each body atom has a relation symbol and an ordered tuple of variables of the required arity. The head is an ordered tuple of variables, each of which occurs in the body. There are no constants, as in the syntax of the cited authors. Body positions count separately, even for identical atoms.

A bag database $D$ gives each ground fact $B$ a natural number $D(B)$, nonzero for only finitely many facts. For an output tuple $t$ of the head arity define

$$
M_Q(D,t)=\sum_{\theta:\,\theta(\bar h)=t}\prod_{j=1}^{m}D(\theta(A_j)).
$$

Here $\theta$ ranges over assignments of the body variables that send every atom to a fact of positive multiplicity. Only values in the finite support can be assigned to variables. With no satisfying assignment the sum is zero. With no variables there is just the empty assignment to test, and an empty product is one. For a Boolean query the output tuple is empty. If every input multiplicity is zero or one, the formula counts satisfying assignments rather than just testing their existence.

## Depends on

- [CQ](conjunctive-queries-and-the-chandra-merlin-theor/cq.md), for conjunctive queries without constants
- [Bag relations and bag relational algebra](../../bags-and-nulls/bag-relations-and-bag-relational-algebra.md)

## Proof depends on

None.

## Expansion

A good expansion starts by checking the formula against §3.2 of the first source cited below, where the answer is the bag union, over the assignment mappings, of the results that they contribute. It then gives a page to the case in which all input multiplicities are zero or one, where the multiplicity is a number of homomorphisms.

## Sources

- S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §2, p. 60, and §3.2, pp. 61–62 (not read; unverified).
- Background: M. Abo Khamis, P. G. Kolaitis, H. Q. Ngo and D. Suciu, *Bag Query Containment and Information Theory*, PODS 2020, §1 (not read; unverified).
