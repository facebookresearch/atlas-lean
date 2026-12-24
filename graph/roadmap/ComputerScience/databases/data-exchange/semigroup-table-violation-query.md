# A Boolean query for violations of the semigroup table laws

Let $G$ be a finite ternary relation and $D$ the set of terms occurring in any of its three columns. There is
a fixed Boolean first-order query $Q$ on $G$ that is false exactly when $G$ is the graph of a total associative
operation $D\times D\to D$.

In detail, $Q$ asks whether at least one of the following holds, with all variables ranging over $D$:

- Some $x,y$ have two distinct outputs: $G(x,y,u)$ and $G(x,y,v)$ with $u\ne v$.
- Some $x,y$ have no output: $\neg\exists u\,G(x,y,u)$.
- Some $x,y,z$ give different results for the two parenthesizations: there are $a,b,u,v$ with
  $G(x,y,a)$, $G(y,z,b)$, $G(a,z,u)$, $G(x,b,v)$ and $u\ne v$.

The query returns $\{()\}$ on a violation and $\varnothing$ otherwise, including when $D$ is empty.

## Depends on

- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)
- [Active domain of a database instance](../dependencies-and-the-chase/active-domain.md)

## Proof depends on

None.

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, *Querying Data Exchange Settings Beyond Positive Queries*, Theory and Practice of Logic Programming 24(2) (2024), 250–278, [authors' version, arXiv:2307.03071v1](https://arxiv.org/abs/2307.03071v1), §2, p. 5, footnote 1 and §4, proof of Theorem 6, p. 10, including footnote 2. They specify the query by its three tests, not by a particular formula. They attribute it to A. Hernich, L. Libkin and N. Schweikardt, *Closed World Data Exchange*, ACM Transactions on Database Systems 36(2) (2011), proof of Proposition 6.1 (not read; unverified).
