# Normal measures extend the club filter

Let $\kappa$ be a [measurable cardinal](../measurable-cardinal.md) and $U$ a [normal measure](normal-ultrafilter.md) on $\kappa$, that is, a normal, nonprincipal, $\kappa$-complete ultrafilter on $\kappa$. Then

1. every [club set](../../infinitary-combinatorics/clubs-and-stationary-sets-in-well-orders/is-club.md) of $\kappa$ belongs to $U$; and
2. $U$ is closed under diagonal intersections: if $X_i \in U$ for every $i < \kappa$, then $\triangle_{i < \kappa} X_i = \{\alpha < \kappa : \alpha \in X_i \text{ for all } i < \alpha\} \in U$.

Consequently every set in $U$ is [stationary](../../infinitary-combinatorics/clubs-and-stationary-sets-in-well-orders/is-stationary.md) in $\kappa$. Both parts follow from normality applied to a regressive function: for a club $C \notin U$ the function $i \mapsto \max(C \cap i)$, and for a diagonal intersection not in $U$ the function sending $j$ to the least $i < j$ with $j \notin X_i$.

## Depends on

- [Measurable cardinal](../measurable-cardinal.md)
- [Normal ultrafilter](normal-ultrafilter.md)
- [Club set](../../infinitary-combinatorics/clubs-and-stationary-sets-in-well-orders/is-club.md)
- [Stationary set](../../infinitary-combinatorics/clubs-and-stationary-sets-in-well-orders/is-stationary.md)

## Sources

- P. Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>: Section 21, Lemma 177 with its proof.
- K. J. Williams, *Math 655 lecture notes, Part 1.1: Measurable cardinals*, 2019, <https://kamerynjw.net/teaching/2019/math655/part1.1.pdf>: Definition 34, Exercise 40 and Proposition 41.
