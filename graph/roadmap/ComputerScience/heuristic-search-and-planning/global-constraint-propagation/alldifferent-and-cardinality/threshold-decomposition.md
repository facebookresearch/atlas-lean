# Threshold decomposition of ALLDIFFERENT

Let $n,d\ge 1$ and let $X_1,\ldots,X_n$ be distinct variables with nonempty domains in $\{1,\ldots,d\}$. The **threshold decomposition** of ALLDIFFERENT retains the Boolean interval indicators and capacities of the interval-membership decomposition but defines membership using threshold tests. For each $1\le i\le n$ introduce Booleans $B_{ik}$ for $1\le k\le d$ and impose

$$
B_{ik}=1\quad\Longleftrightarrow\quad X_i\le k.
$$

Write $B_{i0}=0$ for the constant truth value of $X_i\le 0$. For every integer interval $1\le l\le u\le d$ with $u-l<n$, impose the following constraint for each $i$ on the Boolean $A_{ilu}$ and the following single inequality for the interval:

$$
A_{ilu}=1\quad\Longleftrightarrow\quad (B_{i,l-1}=0\ \land\ B_{iu}=1),
\qquad \sum_{i=1}^{n} A_{ilu}\le u-l+1.
$$

The threshold constraints replace the direct tests $A_{ilu}=1\Longleftrightarrow X_i\in[l,u]$; the capacity inequalities do not change.

## Depends on

- [The ALLDIFFERENT constraint](alldifferent-constraint.md): the constraint being decomposed.
- [Interval-membership decomposition](interval-membership-decomposition.md): supplies the interval indices, indicators, and capacities retained here.

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, [“Decompositions of All Different, Global Cardinality and Related Constraints”](https://www.ijcai.org/Proceedings/09/Papers/077.pdf), IJCAI 2009, §2 (values $1$ through $d$) and §3, equations (2)–(4), p. 420.
