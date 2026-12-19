# Interval-membership decomposition of ALLDIFFERENT

Let $n,d\ge 1$ and let $X_1,\ldots,X_n$ be distinct variables with nonempty domains in $\{1,\ldots,d\}$. The **interval-membership decomposition** of their ALLDIFFERENT constraint introduces a Boolean $A_{ilu}\in\{0,1\}$ for each $1\le i\le n$ and each integer interval $[l,u]$ with $1\le l\le u\le d$ and $u-l<n$. For each such $i,l,u$, impose the membership constraint

$$
A_{ilu}=1\quad\Longleftrightarrow\quad l\le X_i\le u.
$$

For each such interval impose one capacity constraint on its indicators:

$$
\sum_{i=1}^{n} A_{ilu}\le u-l+1.
$$

There are $O(nd^2)$ membership indicators. Here $d$ is the length of the value range, not the size of any particular domain.

## Depends on

- [The ALLDIFFERENT constraint](alldifferent-constraint.md): the constraint being decomposed.

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, [“Decompositions of All Different, Global Cardinality and Related Constraints”](https://www.ijcai.org/Proceedings/09/Papers/077.pdf), IJCAI 2009, §2 (value range) and §3, equations (1)–(2), p. 420.
