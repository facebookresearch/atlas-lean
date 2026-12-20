# Hall and overloaded intervals

Let $n,d\ge 1$ be integers and let $D_i\subseteq\{1,\dots,d\}$ be the nonempty domain of the $i$th variable in an ALLDIFFERENT constraint, for $1\le i\le n$. For an integer interval $J=[a,b]$ with $1\le a\le b\le d$, let $m(J)$ be the number of indices $i$ with $D_i\subseteq J$. Equivalently, $m(J)$ counts the domain hulls $[\min D_i,\max D_i]$ contained in $J$, since $J$ is an interval. The count is over variable indices, even when two domains are identical.

The interval $J$ is a **Hall interval** if $m(J)=b-a+1$. It is **overloaded** if $m(J)>b-a+1$. In any injective choice of one value from each domain hull, the variables counted by a Hall interval use all its values. An overloaded interval makes such a choice impossible.

## Depends on

- [The ALLDIFFERENT constraint and its value graph](alldifferent-constraint.md): the distinct variables and their domains.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper, and T. Walsh, “Decompositions of All Different, Global Cardinality and Related Constraints,” [IJCAI 2009](https://www.ijcai.org/proceedings/2009/77), pp. 419–424. [arXiv:0905.3755v1](https://arxiv.org/pdf/0905.3755v1), §3, opening definition of a Hall interval and the capacity condition in equation (2) (PDF p. 2).
