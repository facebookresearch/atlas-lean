# Building and probing a witness index

One pass over the grant occurrences builds the set of source and unit pairs that have a matching grant. One pass over the observation occurrences then keeps exactly those occurrences whose every source pairs with their unit in that set.

Let $\Sigma$, $M$, $k$, $S$, $G$, $t$ and $p$ be as in [Eligibility across the sources of an observation](source-indexed-eligibility.md), and let $K$ be the set of unit keys. Let $L=(g_1,\dots,g_n)$, with $g_j=(s_j,a_j,q_j,b_j,e_j)$, be a finite list in which each grant tuple $g$ occurs exactly $G(g)$ times, in any order. Let $O=(o_1,\dots,o_N)$ be a finite list in which each observation $o$ occurs exactly $m(o)$ times. Write $\mu_j$ for the matching test $q_j=p\land b_j\le t<e_j$. The **witness index** is the finite set $W_n\subseteq\Sigma\times K$ given by the prefix fold

$$
 W_0=\varnothing,\qquad
 W_j=\begin{cases} W_{j-1}\cup\{(s_j,a_j)\} & \text{if } \mu_j,\\ W_{j-1} & \text{otherwise,}\end{cases}\qquad 1\le j\le n.
$$

The **probe** of an observation is $\pi(o)\iff\forall s\in S(o),\ (s,k(o))\in W_n$. The **probe output** is the list $R_N$ given by $R_0=()$ and, for $1\le r\le N$, $R_r=R_{r-1}$ followed by $o_r$ if $\pi(o_r)$, and $R_r=R_{r-1}$ otherwise. Its bag $F$ gives each $o$ the number of positions of $R_N$ that hold $o$.

## Types and decisions

- **Decision assumptions.** Equality on $\Sigma$, on $K$ and on purposes is decidable, and the clock's order is a decidable linear order. Then each $\mu_j$ is decidable, membership in a finite subset of $\Sigma\times K$ is decidable by componentwise equality, and $\pi(o)$ is a finite conjunction of membership tests.
- **What the index holds.** Only pairs: no grant tuples, intervals or counts. Each fold operates on a shorter unprocessed suffix at each step. The probe only appends an observation and never tests two observations for equality. If multiplicities are computed by counting equal list elements, also supply decidable equality on observations; it is unnecessary for the filtering decision itself. Each $W_j$ is finite with $|W_j|\le j$, and $W_{j-1}\subseteq W_j$.
- **Work.** The scan makes $n$ matching tests and at most $n$ insertions. The probe makes at most $\sum_{r=1}^{N}|S(o_r)|$ membership tests, attaining that count if it tests every source without short-circuiting. These are operation counts, not a running-time bound for an unspecified set representation. The scan never reads $O$, and the probe reads $W_n$, never $L$.
- **Order of the passes.** Every probe uses the finished index $W_n$. Probing against an earlier prefix $W_j$ with $j<n$ is a different procedure, treated as a failure case on [The witness index computes source-indexed eligibility](witness-index-correctness.md).

## Zero and empty boundaries

- **No grants** ($n=0$): $W_0=\varnothing$. Every probe fails, because every source set is nonempty, so the output is empty.
- **No observations** ($N=0$): the output is empty whatever $L$ is.
- **Non-matching grants.** A grant for another purpose, one with $t<b$ or $t\ge e$, and one with $b=e$ leave the index unchanged.
- **Repeated grants.** A second insertion of the same pair leaves the set unchanged.

## Relation to a hash join

The two passes are the build and probe phases of a basic hash join, specialized in three ways. The build side is the grant list, filtered by the matching test during the scan, and the stored key is the pair (source, unit) with no payload. The probe looks up one key per source of the observation and combines the answers by conjunction. A passing observation is emitted once, as itself, instead of being concatenated with each matching build tuple. The hash function and the handling of its collisions do not appear: the definition fixes the finite set that such a table represents and its exact membership test. The model is mathematical, with invented inputs; it describes no real access system.

## Worked check

Take the toy data of [Eligibility across the sources of an observation](source-indexed-eligibility.md), with $t=4$ and $p=\texttt{study}$. List the grants as
$g_1=(\alpha,u,\texttt{study},0,5)$, $g_2=(\beta,u,\texttt{study},0,3)$, $g_3=(\alpha,u,\texttt{study},0,5)$, $g_4=(\beta,v,\texttt{audit},0,10)$, $g_5=(\alpha,v,\texttt{study},0,10)$, $g_6=(\beta,v,\texttt{study},2,9)$.

| $j$ | $\mu_j$ | $W_j$ |
| --- | --- | --- |
| 0 | | $\varnothing$ |
| 1 | true | $\{(\alpha,u)\}$ |
| 2 | false: $4\not<3$ | $\{(\alpha,u)\}$ |
| 3 | true, pair already present | $\{(\alpha,u)\}$ |
| 4 | false: purpose | $\{(\alpha,u)\}$ |
| 5 | true | $\{(\alpha,u),(\alpha,v)\}$ |
| 6 | true | $\{(\alpha,u),(\alpha,v),(\beta,v)\}$ |

Probe $O=(y,x,z,y)$. Each copy of $y$ needs $(\alpha,u)$ and $(\beta,u)$ and fails on the second; $x$ needs $(\alpha,u)$ and passes; $z$ needs $(\alpha,v)$ and $(\beta,v)$ and passes. So $R_4=(x,z)$, and $F$ holds $x$ once and $z$ once, which is $E_\Sigma(M,G,4,\texttt{study})$ in that page's table.

## Proof plan

Both passes are folds over finite lists, so they terminate after $n$ and $N$ steps. Induction on $j$ gives $|W_j|\le j$ and $W_{j-1}\subseteq W_j$. Decidability is as listed above. That the output equals the source-indexed eligible bag is [The witness index computes source-indexed eligibility](witness-index-correctness.md).

## Depends on

- [Eligibility across the sources of an observation](source-indexed-eligibility.md)
- [Bag relations and bag relational algebra](../../bags-and-nulls/bag-relations-and-bag-relational-algebra.md)

## Proof depends on

None.

## Sources

- [Carnegie Mellon University 15-445/645, Fall 2024, Lecture #12 notes "Joins Algorithms", §5 "Hash Join", "Basic Hash Join", p. 3](https://15445.courses.cs.cmu.edu/fall2024/notes/12-joins.pdf): the build phase scans one relation and populates a hash table keyed by the join attributes; the probe phase scans the other relation, hashes each tuple's join attributes, and examines the original key values because of collisions. The notes describe an inner equijoin that emits concatenated pairs; the key-only table, the per-source conjunction and the once-per-occurrence output are this page's specialization.
- [PostgreSQL 16, §9.23.1, `EXISTS`](https://www.postgresql.org/docs/16/functions-subquery.html): a correlated `EXISTS` filter is like an inner join on the matching column, but produces at most one output row for each outer row even if several rows match. The probe output follows that semantics, one test per source.
- [Green, Karvounarakis and Tannen, *Provenance Semirings* (2007), §3, Definitions 3.1–3.2](https://web.cs.ucdavis.edu/~green/papers/pods07.pdf): finite bags as natural-number annotations with finite support, which the lists $L$ and $O$ enumerate.
