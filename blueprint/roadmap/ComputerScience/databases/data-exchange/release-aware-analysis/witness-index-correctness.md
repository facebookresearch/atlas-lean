# The witness index computes source-indexed eligibility

The two-pass witness index returns exactly the source-indexed eligible bag: the same observations with the same multiplicities, for every order of the inputs and every number of duplicate grants.

For every set of sources $\Sigma$, finite observation bag $M$ with unit key $k$ and finite nonempty source sets $S(o)\subseteq\Sigma$, finite bag $G$ of source-tagged grants, lists $L=(g_1,\dots,g_n)$ and $O=(o_1,\dots,o_N)$ enumerating $G$ and $M$, time $t$ and purpose $p$, with $W_j$, $\pi$ and $F$ as in [Building and probing a witness index](witness-index-scan.md):

1. **Prefix invariant.** For every $0\le j\le n$ and every $(s,a)\in\Sigma\times K$, $(s,a)\in W_j$ if and only if some $i$ with $1\le i\le j$ has $s_i=s$, $a_i=a$, $q_i=p$ and $b_i\le t<e_i$.
2. **Sound and complete index.** For every $(s,a)\in\Sigma\times K$, $(s,a)\in W_n\iff A_{G_s}(a,t,p)$, with $A$ as in [An eligible bag of observations](eligible-observation-bag.md). Hence $W_n$ depends on $L$ only through the support of $G$: it is unchanged when $L$ is reordered or when further copies of grant tuples already in $L$ are inserted.
3. **Exact output.** For every observation $o$, $\pi(o)\iff\operatorname{Elig}_G(o,t,p)$, and the output bag is the source-indexed eligible bag of [Eligibility across the sources of an observation](source-indexed-eligibility.md): $F=E_\Sigma(M,G,t,p)$, so $F(o)=m(o)$ if $\operatorname{Elig}_G(o,t,p)$ and $F(o)=0$ otherwise.
4. **Witnessed output.** If $F(o)>0$ then for every $s\in S(o)$, and so for at least one, some position $i$ of $L$ has $s_i=s$, $a_i=k(o)$, $q_i=p$ and $b_i\le t<e_i$.

## Reference semantics

The declarative specification is $E_\Sigma$, a selection of $M$ by a predicate with one universal and one existential quantifier. Parts 2 and 3 say that the procedure meets it as an equality of bags, not only of counts or sums, so every count, known-value count and sum computed from the output agrees with the one computed from $E_\Sigma$.

## Proof plan

1. Induction on $j$. For $j=0$ the index is empty and no $i$ exists. In the step, if $\mu_j$ fails then $W_j=W_{j-1}$, and position $j$ is not a witness because its own test fails, so both sides are unchanged. If $\mu_j$ holds, membership in $W_{j-1}\cup\{(s_j,a_j)\}$ means membership in $W_{j-1}$ or equality with $(s_j,a_j)$, and the second disjunct is exactly the witness $i=j$.
2. Take $j=n$. Because $L$ lists the occurrences of $G$, a position $i$ with $g_i=(s,a,q,b,e)$ exists if and only if that tuple has positive multiplicity in $G$, that is, if and only if $(a,q,b,e)$ lies in $G_s$. The right side of part 1 then reads $A_{G_s}(a,t,p)$. It depends only on which tuples occur in $L$, which reordering and repetition preserve.
3. Unfold $\pi(o)$ to $\forall s\in S(o),\ (s,k(o))\in W_n$ and rewrite each membership with part 2. The probe test depends only on the value $o$, so the $m(o)$ positions of $O$ that hold $o$ are all kept or all dropped. Induction on $r$ shows that the number of positions of $R_r$ holding $o$ is the number of $r'\le r$ with $o_{r'}=o$ when $\pi(o)$ holds, and zero otherwise. At $r=N$ this is $m(o)$ or $0$. Bags with equal multiplicities are equal.
4. By part 3, $\operatorname{Elig}_G(o,t,p)$ holds. For an arbitrary $s\in S(o)$, parts 1 and 2 give a witnessing position in the completed grant list. Nonemptiness of $S(o)$ then supplies at least one such source and position.

## Edge cases

| Case | Input change | Result |
| --- | --- | --- |
| No grants | $n=0$ | $W_n=\varnothing$; $F$ is the zero bag for every $M$ |
| No observations | $N=0$ | $F$ is the zero bag for every $L$ |
| Upper end | every grant with source $s$, unit $a$ and purpose $p$ has $e=t$ | $(s,a)$ is absent |
| Lower end | $q=p$ and $t=b<e$ | the grant's pair enters the index |
| Empty interval | $b=e$ | the grant never enters the index |
| Duplicate grant | insert a copy of some $g_j$ anywhere in $L$ | the same $W_n$ and the same $F$ |
| Reordering | permute $L$ or $O$ | the same $W_n$ and the same $F$ |

On the worked data of [Building and probing a witness index](witness-index-scan.md), with $p=\texttt{study}$: at $t=4$ the output holds $x$ once and $z$ once; at $t=1$ it holds $x$ once and $y$ twice, so both occurrences of $y$ survive and no more. Both equal the corresponding rows of the table on [Eligibility across the sources of an observation](source-indexed-eligibility.md).

## Failure cases

The first five variants can break exact output on the worked data with $p=\texttt{study}$. The last variant distinguishes exact output from the stronger claim that a surviving observation has a witness.

- **Counting witnesses.** If the build stores every matching grant occurrence and the probe emits one copy of $o$ per choice of a matching grant for each source of $o$, then at $t=1$ each copy of $x$ is emitted twice (two copies of its $\alpha$ grant), and each copy of $y$ twice ($2\cdot 1$ choices), so $y$ appears four times. This is the multiplicity of a bag join, not of the existence filter.
- **Index keyed by unit alone.** At $t=4$ the index $\{u,v\}$ admits $y$ twice, although $\beta$ has no matching grant for $u$.
- **Existential probe.** Testing whether some $s\in S(o)$ has its pair in $W_n$ also admits $y$ twice at $t=4$.
- **Probing a prefix.** Probing $O$ against $W_4=\{(\alpha,u)\}$ instead of $W_6$ at $t=4$ drops $z$. Since $W_j\subseteq W_n$, a prefix probe returns a sub-bag of the correct output: it stays sound and loses completeness.
- **Closed interval.** Testing $b\le t\le e$ admits $x$ at $t=5$.
- **Empty source set.** Drop the nonemptiness hypothesis and add an observation $w$ with $S(w)=\varnothing$. With $L$ empty the probe passes $w$ vacuously, and $\operatorname{Elig}_G(w,t,p)$ is vacuously true as well, so parts 1 to 3 still hold; part 4 fails, since $w$ is output with no grant anywhere.

## Depends on

- [Building and probing a witness index](witness-index-scan.md)
- [Eligibility across the sources of an observation](source-indexed-eligibility.md)
- [An eligible bag of observations](eligible-observation-bag.md)

## Proof depends on

- [Building and probing a witness index](witness-index-scan.md)
- [Eligibility across the sources of an observation](source-indexed-eligibility.md)
- [An eligible bag of observations](eligible-observation-bag.md)
- [Bag relations and bag relational algebra](../../bags-and-nulls/bag-relations-and-bag-relational-algebra.md)

## Sources

- [Carnegie Mellon University 15-445/645, Fall 2024, Lecture #12 notes "Joins Algorithms", §5 "Hash Join", "Basic Hash Join", p. 3](https://15445.courses.cs.cmu.edu/fall2024/notes/12-joins.pdf): after the build phase the table holds the build relation keyed by its join attributes, and a probe finds exactly the build tuples whose key values equal the probe tuple's, examining the original values to rule out collisions. Parts 1 and 2 are this claim for a key-only table built from the grants that pass the matching test.
- [PostgreSQL 16, §9.23.1, `EXISTS`](https://www.postgresql.org/docs/16/functions-subquery.html): a correlated `EXISTS` filter produces at most one output row for each outer row even if several rows match. Part 3 applies it once per source and conjoins the results; the failure case "Counting witnesses" is the inner join that the same paragraph contrasts with it.
- [Green, Karvounarakis and Tannen, *Provenance Semirings* (2007), §3, Definitions 3.1–3.2](https://web.cs.ucdavis.edu/~green/papers/pods07.pdf): on natural-number annotations, selection multiplies each multiplicity by a zero-or-one predicate, and a bag is determined by its multiplicities. Part 3 identifies the probe output with that selection.
