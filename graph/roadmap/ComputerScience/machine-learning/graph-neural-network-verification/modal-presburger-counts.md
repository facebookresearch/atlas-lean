# Modal formulas with local and global Presburger counts

Let $n\ge 0$. An $\mathrm{MP}^2$ formula tests a vertex $x$ of a finite nonempty graph with edge relation $E$ and $n$ vertex colors $U_1,\ldots,U_n$. The colors are arbitrary subsets of the vertex set $V$. Edges are directed and loops are allowed.

Start with truth and the tests $U_j(x)$ for $1\le j\le n$. Close under negation, conjunction and the following rule. For previously formed formulas $\varphi_i$, form the comparison

$$
\sum_{i=1}^k \lambda_i\,\#y[\epsilon_i(x,y)\land\varphi_i(y)]\ \mathrel{\bowtie}\ \delta.
$$

The coefficients $\lambda_i$ and threshold $\delta$ are integers, and $\bowtie$ is one of $=,\ne,\le,\ge,<,>$. At $x=v$, each count is the number of vertices $u$ satisfying $\varphi_i$ in the set selected by its guard:

- $E(x,y)$ selects the out-neighbors of $v$;
- $E(y,x)$ selects the in-neighbors of $v$;
- $\top$ selects all of $V$, including $v$.

The comparison is evaluated in the integers, with an empty count equal to zero. The local fragment forbids the third guard.

For coding here, use a list of integers starting with $n$, followed by one formula in prefix order. Tags $0,1,2,3,4$ denote truth, a color test followed by its index, negation followed by its operand, conjunction followed by both operands, and a comparison, respectively. A comparison carries the relation index, $\delta$, the term count $k$, then each coefficient, guard index and operand formula in order. Index relations and guards from zero in the orders above. Allow $k=0$ by convention, with sum zero. This list format is a convention, not part of the source syntax.

## Depends on

- [NGraph](ngraph.md)

## Proof depends on

None.

## Sources

- M. Benedikt, C.-H. Lu, B. Motik and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://doi.org/10.4230/LIPIcs.ICALP.2024.127), ICALP 2024, LIPIcs 297, article 127, §2, Definitions 1, 6 and 9 and the paragraph on the local fragment, pp. 127:3, 127:5–6.
