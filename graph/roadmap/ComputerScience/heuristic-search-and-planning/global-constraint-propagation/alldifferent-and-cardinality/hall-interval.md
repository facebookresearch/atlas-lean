# Hall intervals for ALLDIFFERENT

Let $X_1,\ldots,X_n$ be distinct variables constrained to take pairwise different values, with nonempty domains $D_i\subseteq\{1,\ldots,d\}$, where $n,d\ge 1$. For an integer interval $I=[a,b]=\{a,a+1,\ldots,b\}$ with $1\le a\le b\le d$, put

$$
H(I)=\{i\in\{1,\ldots,n\}:D_i\subseteq I\}.
$$

The interval is a **Hall interval** if $|H(I)|=b-a+1$. The count is of domains *wholly contained* in $I$, not domains that merely meet it. The case $|H(I)|>b-a+1$ is called **overload**.

## Depends on

- [The ALLDIFFERENT constraint](alldifferent-constraint.md): the variables whose domains are counted.

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, [“Decompositions of All Different, Global Cardinality and Related Constraints”](https://www.ijcai.org/Proceedings/09/Papers/077.pdf), IJCAI 2009, §3, p. 420, definition preceding Example 1.
- J.-F. Puget, [“A Fast Algorithm for the Bound Consistency of Alldiff Constraints”](https://cdn.aaai.org/AAAI/1998/AAAI98-051.pdf), AAAI 1998, §2, definition of a Hall interval, and §3, the strict excess test.
