# A first-order test for a semigroup table

Let $G$ be the sole relation of a finite target instance, with $G(a,b,c)$ recording a proposed product of $a$ and $b$ with value $c$. Take the carrier to be the values occurring in any coordinate of $G$. Hernich, Libkin and Schweikardt's Boolean sentence is the conjunction of the following universally closed clauses:

1. **Single-valuedness:** $G(x,y,z)\land G(x,y,z')\to z=z'$.
2. **Associativity:** $G(x,y,u)\land G(y,z,v)\land G(x,v,w)\to G(u,z,w)$.
3. **Totality:** for every two triples $\bar x=(x_1,x_2,x_3)$ and $\bar y=(y_1,y_2,y_3)$,

    $$
    G(\bar x)\land G(\bar y)\;\to\;\bigwedge_{1\le i,j\le 3}\exists z\,G(x_i,y_j,z).
    $$

The sentence is true if and only if $G$ is the graph of a total associative binary operation on that carrier. Totality tests **all nine** coordinate pairs, not just pairs of first coordinates. On the empty relation the universal clauses are vacuous; they impose no nonemptiness condition. The negation of the sentence tests for a failure, not for a valid multiplication table.

## Depends on

- [Relational calculus queries](../../relational-calculus/relational-calculus-and-domain-independence.md)
- [Active domain of a database](../../conjunctive-queries/database-active-domain.md)
- [Semigroups and semigroup presentations](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)

## Proof depends on

None.

## Sources

- A. Hernich, L. Libkin and N. Schweikardt, “Closed World Data Exchange,” *ACM Transactions on Database Systems* **36** (2011), Article 14, §4.2, (4.8)–(4.10), and Appendix C, proof of Proposition 6.1, displayed sentence and the characterization immediately following it ([open author version](https://www.pure.ed.ac.uk/ws/files/17831502/Hernich_Libkin_ET_AL_2011_Closed_World_Data_Exchange.pdf)). The associativity clause above follows the display in Appendix C.
