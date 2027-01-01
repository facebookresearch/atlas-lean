# Unification of tuples with marked nulls

Let $C$ and $N$ be disjoint countably infinite sets of constants and marked nulls, respectively. Fix an integer $k \ge 0$ and let $\bar t=(t_1,\ldots,t_k)$ and $\bar s=(s_1,\ldots,s_k)$ be tuples in $(C\cup N)^k$. Let $A$ be the set of symbols occurring in either tuple. The tuples **unify** if there is a map $h\colon A\to C$ such that $h(c)=c$ for every $c\in A\cap C$ and $h(t_i)=h(s_i)$ for every $1\le i\le k$. A repeated null receives the same constant at every occurrence, including across the two tuples. Distinct nulls may receive the same constant.

## Depends on

- [Incomplete databases, possible worlds and certain answers](incomplete-databases-possible-worlds-and-certain-answers.md)

## Proof depends on

None.

## Sources

- L. Libkin, “SQL’s Three-Valued Logic and Certain Answers”, ACM Transactions on Database Systems 41(1) (2016), §4, p. A:8, definition of tuple unification (author version: https://homepages.inf.ed.ac.uk/libkin/papers/tods16.pdf).
