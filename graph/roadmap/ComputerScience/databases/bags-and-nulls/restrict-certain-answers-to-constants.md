# Restricting certain answers with nulls to constants

Let $C$ and $N$ be disjoint countably infinite sets of constants and marked nulls, respectively. Let $D$ be an incomplete relational database with finite relations and entries in $C\cup N$, and let $A$ be the set of symbols occurring in its tuples. A valuation $h\colon A\to C$ fixes each constant in $A$. Write $h(D)$ for the complete database obtained by applying $h$ to every entry, and apply $h$ to tuples coordinatewise. Let $Q$ be a first-order query over the relational schema of $D$ with $k\ge 0$ free variables in a fixed order. On a complete database $E$ over that schema, $Q(E)$ consists of the satisfying $k$-tuples under classical first-order semantics, with assignments and quantifiers ranging over the values occurring in $E$. Define $\mathrm{cert}(Q,D)=\bigcap_h Q(h(D))$, where $h$ ranges over all valuations, and let $\mathrm{cert}_{\bot}(Q,D)$ consist of the tuples $\bar u\in A^k$ for which $h(\bar u)\in Q(h(D))$ for every valuation $h$. Then $\mathrm{cert}(Q,D)=\mathrm{cert}_{\bot}(Q,D)\cap C^k$.

## Depends on

- [Incomplete databases, possible worlds and certain answers](incomplete-databases-possible-worlds-and-certain-answers.md)

## Proof depends on

None.

## Sources

- L. Libkin, “SQL’s Three-Valued Logic and Certain Answers”, ACM Transactions on Database Systems 41(1) (2016), §2, p. A:4, and §5, Definition 5.1 and Proposition 5.2, first clause, pp. A:9–A:10 (author version: https://homepages.inf.ed.ac.uk/libkin/papers/tods16.pdf).
