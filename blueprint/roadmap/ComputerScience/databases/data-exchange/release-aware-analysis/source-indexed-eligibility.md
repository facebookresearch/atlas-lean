# Eligibility across the sources of an observation

An observation drawn from several sources survives only when every one of those sources has a matching grant. Within one source a single witness suffices; across sources the tests are conjoined.

Let $\Sigma$ be a set of sources and $M$ a finite bag of observations with multiplicities $m(o)$, a total unit key $k(o)$ and a total source map $S(o)$, where each $S(o)$ is a finite **nonempty** subset of $\Sigma$. Let $G$ be a finite bag of source-tagged grants $(s,a,q,b,e)$: source, unit, purpose, start and end, with $b\le e$. For each source $s$ let $G_s$ be the bag of grants $(a,q,b,e)$ whose multiplicity is $G(s,a,q,b,e)$. Sources, unit keys and purposes have decidable two-valued equality; times belong to one linearly ordered clock with decidable order. Fix a time $t$ and a purpose $p$. With $A$ the existence test of [An eligible bag of observations](eligible-observation-bag.md), define

$$
 \operatorname{Elig}_G(o,t,p)\iff \forall s\in S(o),\ A_{G_s}(k(o),t,p),
$$

that is, for every $s\in S(o)$ some $(s',a,q,b,e)$ of positive multiplicity in $G$ has $s'=s$, $a=k(o)$, $q=p$ and $b\le t<e$. The **source-indexed eligible bag** $E_\Sigma(M,G,t,p)$ gives each observation $o$ multiplicity $m(o)$ if $\operatorname{Elig}_G(o,t,p)$ and $0$ otherwise.

## Finite data and decision

The universal quantifier ranges over the finite set $S(o)$ and each existential one over the finite support of $G$. So $\operatorname{Elig}_G(o,t,p)$ is decided by at most $|S(o)|\cdot|\operatorname{supp}G|$ evaluations of the matching test, each consisting of three equality tests and two order comparisons. The support of $E_\Sigma(M,G,t,p)$ is contained in that of $M$, so it is a finite bag. Equal observations have the same unit key and the same source set: occurrences that differ in occasion or in the sources they came from are different observations.

## Zero and empty boundaries

- **Empty source set.** Excluded by hypothesis. Over $S(o)=\varnothing$ the universal test is vacuously true, so $o$ would survive with no grant at all.
- **A source with no grants.** If $G_s$ is the zero bag, $A_{G_s}$ is false at every unit, and every observation with $s\in S(o)$ gets multiplicity zero.
- **Empty inputs.** The zero observation bag gives the zero bag. So does the zero grant bag, because every source set is nonempty.
- **Interval ends.** The interval is half open: a grant with the matching source, unit and purpose is active at its start only if $t=b<e$. It is inactive at $t=e$; a grant with $b=e$ never matches.
- **Multiplicity.** A surviving observation keeps exactly $m(o)$ copies, however many sources it has and however many grants witness each of them.

## Special case and contrasts

If $S(o)=\{s_0\}$ for every observation, then $E_\Sigma(M,G,t,p)=E(M,G_{s_0},t,p)$, the single-source eligible bag. Two other combinations give different bags. Take $S(o)=\{\alpha,\beta\}$ with a matching grant in $G_\alpha$ and none in $G_\beta$. Then $o$ has multiplicity zero here, but an existential test over $S(o)$ keeps it, and so does a single test against the grants of all sources pooled into one bag. Requiring every source is a stipulated choice of this mathematical model, not a rule derived from SQL or from provenance. All inputs are invented toy data, and no real access system is described.

## Worked check

Sources $\alpha,\beta$; units $u,v$; purposes `study` and `audit`. The grant bag $G$ holds $(\alpha,u,\texttt{study},0,5)$ twice and $(\beta,u,\texttt{study},0,3)$, $(\alpha,v,\texttt{study},0,10)$, $(\beta,v,\texttt{study},2,9)$, $(\beta,v,\texttt{audit},0,10)$ once each. The observation bag $M$ holds $x$ once with $k(x)=u$, $S(x)=\{\alpha\}$; $y$ twice with $k(y)=u$, $S(y)=\{\alpha,\beta\}$; and $z$ once with $k(z)=v$, $S(z)=\{\alpha,\beta\}$.

| Time and purpose | $\operatorname{Elig}$ of $x,y,z$ | $E_\Sigma(M,G,t,p)$ |
| --- | --- | --- |
| $t=1$, `study` | true, true, false | $x$ once, $y$ twice |
| $t=4$, `study` | true, false, true | $x$ once, $z$ once |
| $t=5$, `study` | false, false, true | $z$ once |
| $t=4$, `audit` | false, false, false | zero bag |

At $t=4$, source $\beta$'s only `study` grant for $u$ ends at $3$, so $y$ fails although $\alpha$ has two witnesses. At $t=1$ the grant $(\beta,v,\texttt{study},2,9)$ has not started. At $t=5$ both $\alpha$ grants for $u$ have ended. Under `audit` only $\beta$ has a grant for $v$, so $z$ fails at $\alpha$. The existential or pooled reading at $t=4$, `study`, would keep $y$ twice.

## Proof plan

Decidability is bounded quantification over the finite sets $S(o)$ and $\operatorname{supp}G$. Finiteness of the result follows from support inclusion. For the special case, the conjunction over $\{s_0\}$ has the single conjunct $A_{G_{s_0}}(k(o),t,p)$, which is the test of the single-source page; compare multiplicities at each observation. The contrasts and the worked check are direct evaluations.

## Depends on

- [An eligible bag of observations](eligible-observation-bag.md)
- [Bag relations and bag relational algebra](../../bags-and-nulls/bag-relations-and-bag-relational-algebra.md)

## Proof depends on

None.

## Sources

- [PostgreSQL 16, §9.23.1, `EXISTS`](https://www.postgresql.org/docs/16/functions-subquery.html): the result is true if the subquery returns at least one row and false if it returns none. This is the per-source test. [§9.23.5, `ALL`](https://www.postgresql.org/docs/16/functions-subquery.html) is true "if all rows yield true (including the case where the subquery returns no rows)"; that vacuous case is the one the nonemptiness hypothesis excludes. SQL's three-valued results with null are outside this two-valued model. [§8.17.3, inclusive and exclusive bounds](https://www.postgresql.org/docs/16/rangetypes.html) supplies the half-open interval convention.
- [Green, Karvounarakis and Tannen, *Provenance Semirings* (2007), §3, Definitions 3.1–3.2](https://web.cs.ucdavis.edu/~green/papers/pods07.pdf): finite support, and selection on natural-number annotations, which multiplies a multiplicity by a zero-or-one predicate. The eligible bag is that selection with the predicate $\operatorname{Elig}_G(\cdot,t,p)$. The sources specify existence, universal comparison and selection; the conjunction across the sources of one observation is this page's stipulation.
