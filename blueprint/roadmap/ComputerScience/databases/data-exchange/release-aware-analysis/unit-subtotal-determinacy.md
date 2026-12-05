# Per-unit subtotals are what every restricted sum needs

A retained summary answers every future restricted sum, whichever units a later filter keeps, exactly when it determines the subtotal of each unit. Singleton filters give necessity; finite addition gives sufficiency.

Let $U$ be a finite set of units. A database $D$ is a finite set $I_D$ of row occurrences with a unit key $h_D:I_D\to U$ and an integer weight $w_D:I_D\to\mathbb Z$. Its per-unit subtotal vector is $\sigma(D)\in\mathbb Z^U$ with $\sigma(D)(u)=\sum_{i\in I_D,\ h_D(i)=u}w_D(i)$, and for $F\subseteq U$ its restricted sum is $Q_F(D)=\sum_{i\in I_D,\ h_D(i)\in F}w_D(i)$; an empty sum is $0$. Let $\mathcal D$ be any class of databases, $R$ any set and $V:\mathcal D\to R$ any function, the retained view. As in [Determinacy of a query by views](../../views-and-query-rewriting/determinacy-of-a-query-by-views.md), $V$ determines a function $Q$ on $\mathcal D$ when $V(D_1)=V(D_2)$ implies $Q(D_1)=Q(D_2)$ for all $D_1,D_2\in\mathcal D$. Then the following are equivalent:

1. $V$ determines $Q_F$ for every $F\subseteq U$;
2. $V$ determines $Q_{\{u\}}$ for every $u\in U$;
3. $V$ determines $\sigma$.

The family of allowed filters matters. If $U$ has two distinct units $u,v$ and $\mathcal D$ is the class of all databases, the total $V=Q_U$ determines $Q_F$ for every $F\in\{\varnothing,U\}$ but does not determine $\sigma$.

## Finite types and boundaries

- **Finiteness.** $U$ is finite, so $\sigma(D)$ is a finite vector; each $I_D$ is finite, so every sum is finite. The equivalence uses no richness of $\mathcal D$ and no property of $V$.
- **No units.** If $U=\varnothing$, every $\sigma(D)$ is the empty vector and $Q_\varnothing=0$, so all three conditions hold for every view, a constant one included.
- **Empty filter.** $Q_\varnothing(D)=0$ for every $D$, so every view determines it.
- **Zero subtotals.** A unit with no rows has subtotal $0$, and so does a unit whose rows have weights $3$ and $-3$. The vector $\sigma$ records sums, not row counts; a count is the restricted sum for the weight that is $1$ on every row, a different weight function.
- **Row-dependent filters.** The family here selects by unit alone. If two rows of one unit have different source sets and a proposed filter keeps only one, its decision is not a subset of units. The theorem does not recover that row's weight from the unit subtotal.
- **Small classes.** On a class with at most one database every view determines every function.

## The allowed family

Singletons are what the proof of necessity uses, but a family need not contain them to suffice: what matters is that each coordinate $\sigma(D)(u)$ is a function of the family's answers. For $U=\{u,v\}$ the family $\{\{u,v\},\{v\}\}$ suffices, since $\sigma(D)(u)=Q_{\{u,v\}}(D)-Q_{\{v\}}(D)$. The family $\{\varnothing,U\}$ does not, by the last clause of the statement. Condition 3 also holds exactly when $\sigma=f\circ V$ on $\mathcal D$ for some function $f$ defined on the image of $V$: put $f(V(D))=\sigma(D)$, which condition 3 makes well defined.

## Proof plan

- **1 implies 2.** Every singleton is a subset of $U$.
- **2 implies 3.** The rows whose key lies in $\{u\}$ are the rows whose key is $u$, so $Q_{\{u\}}(D)=\sigma(D)(u)$. Equal views give equal values at every coordinate, hence equal functions on $U$.
- **3 implies 1.** Write each integer weight as $w=w^+-w^-$ with natural weights $w^+=\max(w,0)$ and $w^-=\max(-w,0)$, identified with their nonnegative integer values. Apply [When a filter can use group totals](filtering-group-totals.md) to each natural-weight family with group key $h_D$ and decision $B(k)=[k\in F]$. Subtract the two finite-sum identities in the integers. Unobserved units contribute zero, so $Q_F(D)=\sum_{u\in F}\sigma(D)(u)$, and equal subtotal vectors give equal restricted sums.
- **The last clause.** Let $D_1$ have one row with key $u$ and weight $1$, and $D_2$ one row with key $v$ and weight $1$. Both have total $1$ and one row, so $Q_U$, and trivially $Q_\varnothing$, agree on them, while $\sigma(D_1)(u)=1\neq0=\sigma(D_2)(u)$.

## Worked check

Take $U=\{u,v,w\}$ and the view $V(D)=(\sigma(D)(u),\ Q_U(D))$. Let $D_1$ have rows with keys and weights $(u,4)$, $(v,2)$, $(w,3)$, and $D_2$ rows $(u,4)$, $(v,1)$, $(v,2)$, $(w,2)$. Both views are $(4,9)$, but $\sigma(D_1)=(4,2,3)$ and $\sigma(D_2)=(4,3,2)$, so $V$ does not determine $\sigma$, and by the theorem some restricted sum is not determined: $Q_{\{v\}}$ is $2$ on $D_1$ and $3$ on $D_2$. The view does determine $Q_\varnothing$, $Q_{\{u\}}$, $Q_U$ and $Q_{\{v,w\}}=Q_U-\sigma(\cdot)(u)$, which is $5$ on both. Retaining the whole vector $\sigma$ answers every filter, for instance $Q_{\{u,w\}}(D_1)=4+3=7$. The case $V=Q_U$ with the filter $\{v\}$ is [A total need not determine a restricted sum](total-and-restricted-sum.md).

## Depends on

- [Determinacy of a query by views](../../views-and-query-rewriting/determinacy-of-a-query-by-views.md)

## Proof depends on

- [Determinacy of a query by views](../../views-and-query-rewriting/determinacy-of-a-query-by-views.md)
- [When a filter can use group totals](filtering-group-totals.md)

## Sources

- [Nash, Segoufin and Vianu, *Views and Queries: Determinacy and Rewriting* (2010), §2, Preliminaries](https://www.di.ens.fr/~segoufin/Papers/Mypapers/views.pdf): $\mathbf V$ determines $Q$ if $\mathbf V(D_1)=\mathbf V(D_2)$ implies $Q(D_1)=Q(D_2)$, and the remark after the definition that a rewriting $R$ with $Q=R\circ\mathbf V$ exists exactly when $\mathbf V$ determines $Q$. The paper states these for queries over relational instances. Here the databases are finite weighted row families and the view is an arbitrary function, so the test is the same implication and the function on the image replaces the rewriting query; the equivalence of conditions 1 to 3 is this page's instance of that test for coordinate and subset sums.
- [Green, Karvounarakis and Tannen, *Provenance Semirings* (2007), §3, Definition 3.2](https://web.cs.ucdavis.edu/~green/papers/pods07.pdf): projection adds the annotations of a fiber, and selection multiplies by a zero-or-one value. With integer weights as annotations in the commutative semiring $(\mathbb Z,+,\cdot,0,1)$, $\sigma(D)(u)$ is the projection onto the unit at $u$ and $Q_F$ is the projection of a selection onto the empty attribute set.
