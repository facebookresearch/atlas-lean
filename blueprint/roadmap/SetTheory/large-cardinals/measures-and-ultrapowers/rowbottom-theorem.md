# Rowbottom's theorem

Let $\kappa$ be a measurable cardinal, let $U$ be a [normal](normal-ultrafilter.md), nonprincipal, $\kappa$-complete ultrafilter on $\kappa$, and let $F : [\kappa]^{<\omega} \to 2$ colour the finite subsets of $\kappa$ with two colours. Then there is $X \in U$ that is homogeneous for $F$ in every dimension: for every $n < \omega$, $F$ is constant on the set $[X]^n$ of $n$-element subsets of $X$.

In particular $\kappa \to (\kappa)^{<\omega}_2$, so every measurable cardinal is a Ramsey cardinal. The proof finds, by induction on $n$, a set $X^n \in U$ homogeneous for $F$ on $[\kappa]^n$, using the diagonal intersection of homogeneous sets for the sections $a \mapsto F(\{i\} \cup a)$, and then takes $X = \bigcap_{n < \omega} X^n$, which lies in $U$ by $\kappa$-completeness.

## Depends on

- [Normal ultrafilter](normal-ultrafilter.md)
- [Measurable cardinal](../measurable-cardinal.md)

## Proof depends on

- [Normal ultrafilters extend the club filter](normal-ultrafilters-extend-the-club-filter.md), for closure under diagonal intersections

## Sources

- P. Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>: Section 23, Theorem 185 (Rowbottom's theorem) with its proof, and Definitions 187 and 188 and Theorem 189.
