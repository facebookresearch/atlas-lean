# Hall-interval decompositions of ALLDIFFERENT

Boolean interval counts suffice to propagate ALLDIFFERENT to range consistency. Replacing direct interval membership by two threshold tests gives a decomposition that propagates bounds consistency.

Let $n,d\ge 1$ be integers. Consider $n$ distinct variables $X_1,\dots,X_n$ in an [ALLDIFFERENT constraint](alldifferent-constraint.md), with nonempty current domains $D_i\subseteq\{1,\dots,d\}$. All intervals below are integer intervals. For each $1\le l\le u\le d$ with $u-l<n$, introduce a Boolean $A_{ilu}$ for each $1\le i\le n$ and post the capacity inequality

$$
\sum_{i=1}^{n} A_{ilu}\le u-l+1.
$$

In the **range form**, post $A_{ilu}=1\iff X_i\in[l,u]$ for each such triple. In the **bounds form**, replace these membership constraints by thresholds $B_{ik}=1\iff X_i\le k$ for $1\le i\le n$ and $1\le k\le d$, the constants $B_{i0}=0$, and the constraints

$$
A_{ilu}=1\iff\bigl(B_{i,l-1}=0\ \land\ B_{iu}=1\bigr).
$$

The auxiliary variables other than the fixed constants are initially unrestricted Booleans. In both forms, a tuple of values for the $X_i$ extends to a solution of the decomposition if and only if its values are pairwise distinct: every interval count then obeys its capacity, and the singleton interval inequalities rule out every repeated value.

**Theorem.** At a common fixpoint of domain consistency on all constraints of the range form, the remaining original domains are range consistent for ALLDIFFERENT. At a common fixpoint of bounds consistency on all constraints of the bounds form, the remaining original domains are bounds consistent for ALLDIFFERENT. In either form, an overloaded interval forces propagation failure rather than a nonempty fixpoint.

In the source's cost model, each reification takes $O(1)$ time per wake-up and each capacity inequality takes $O(n)$ total incremental time down a branch. With domain-change wake-ups for the range form and bound-change wake-ups for the bounds form, the respective total times down one search branch are $O(nd^3)$ and $O(nd^2)$.

## Depends on

- [The ALLDIFFERENT constraint and its value graph](alldifferent-constraint.md): the global relation being decomposed.
- [Generalized arc consistency](../generalized-arc-consistency.md): domain consistency on the range form.
- [Bounds consistency and range consistency](../bounds-and-range-consistency.md): the local bounds test and the two global guarantees.
- [Hall and overloaded intervals](hall-and-overloaded-intervals.md): the interval counts and the failure condition.

## Proof depends on

- [Hall intervals characterize bound support for ALLDIFFERENT](hall-interval-bound-support.md): failure and unsupported values are witnessed by intervals.
- [Support in a Boolean capacity inequality](boolean-capacity-propagation.md): overload fails and a tight capacity forces all other indicators to zero.
- [Bound propagation through interval thresholds](interval-threshold-bound-propagation.md): containment fixes the indicator to one, and exclusion removes any endpoint inside the interval.

## Expansion

An overloaded interval contains the domains of more variables than its length, so it has length less than $n$ and is represented. In either form, the membership constraints force the corresponding indicators to one. The capacity inequality then has no support. By the bound-support characterization, if there is no injective choice from the current domain hulls, some interval is overloaded.

At a nonfailing fixpoint, suppose a current value of $X_i$ has no bound support. The characterization gives a Hall interval containing that value but not containing the whole domain of $X_i$. Its length is less than $n$, because it is filled by variables other than $X_i$. The indicators for those variables are one, so the capacity inequality forces the indicator for $X_i$ to zero. In the range form, the direct membership constraint deletes every value of $D_i$ in the interval, contradicting survival of the unsupported value. In the bounds form, apply the same argument to either endpoint of $D_i$: the threshold constraints delete that endpoint, again contradicting survival. An interval strictly inside the domain hull need not remove any value in the bounds form, because neither endpoint is in it.

In the range form, there are $O(nd^2)$ membership constraints, each woken $O(d)$ times as its integer domain shrinks and its Boolean domain can fix once. In the bounds form, the $O(nd)$ threshold constraints each have $O(d)$ wake-ups, while the $O(nd^2)$ Boolean conjunctions have $O(1)$ wake-ups each. In either form the $O(d^2)$ capacity inequalities contribute $O(nd^2)$ total time.

In the source's Examples 1–2, the initial domains are $[3,4]$, $[1,4]$, $[3,4]$, $[2,5]$, and $\{1\}$, in that order. Excluding the Hall intervals $[1,1]$ and $[3,4]$ from the other variables leaves $X_2=2$ and, in the range form, $D_4=\{2,5\}$. This is an intermediate state: $[2,2]$ is now a Hall interval, so the common fixpoint also removes $2$ from $D_4$. In the bounds form, $[3,4]$ initially removes neither endpoint of $D_4$, but excluding $2$ moves the lower bound into $[3,4]$, so the same interval exclusion then raises it to $5$.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper, and T. Walsh, “Decompositions of All Different, Global Cardinality and Related Constraints,” [IJCAI 2009](https://www.ijcai.org/proceedings/2009/77), pp. 419–424. [arXiv:0905.3755v1](https://arxiv.org/pdf/0905.3755v1), §2 for consistency and branch-cost conventions; §3, equations (1)–(4), Examples 1–2, and Theorems 1–2 (PDF pp. 2–3).
