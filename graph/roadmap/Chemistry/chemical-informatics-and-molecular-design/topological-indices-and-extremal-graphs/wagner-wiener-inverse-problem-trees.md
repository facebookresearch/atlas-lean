# Wagner-Wang-Yu Wiener Index Inverse Problem for Trees

Every integer greater than $10^8$ is the Wiener index of some tree, which reduces the Lepovic-Gutman inverse problem for the Wiener index of trees to a finite verification.

For a finite tree $T$ let $W(T)=\sum_{\lbrace u,v\rbrace}d(u,v)$ be its Wiener index, the sum of shortest-path distances over unordered pairs of distinct vertices. For every integer $N$ with $N>10^8$ there exists a finite tree $T$ with

$$
W(T)=N.
$$

## Context
The inverse problem asks which integers occur as Wiener indices of molecular trees; Lepovic and Gutman conjectured that exactly $49$ positive integers do not occur. These results show that all integers beyond an explicit bound occur, so the conjecture reduces to checking finitely many cases.

## Depends on
None.

## Proof depends on
None.

## Expansion
Wagner studies an explicit family of trees of small diameter whose Wiener index is an explicit quadratic polynomial in a few integer branch parameters. Representing a given large integer as a value of this polynomial is then an additive number-theoretic problem, solved by an elementary representation argument together with explicit estimates that make the threshold effective. Wang and Yu give an independent construction reaching the same conclusion. Prerequisites include the Wiener index formula for the chosen tree family, the additive representation lemma used for its quadratic values, and explicit inequalities establishing the numerical threshold.

## Sources
- S. G. Wagner, A class of trees and its Wiener index, Acta Applicandae Mathematicae 91 (2006) 119-132. [doi:10.1007/s10440-006-9026-5](https://doi.org/10.1007/s10440-006-9026-5)
- H. Wang, G. Yu, All but 49 numbers are Wiener indices of trees, Acta Applicandae Mathematicae 92 (2006) 15-20. [doi:10.1007/s10440-006-9037-2](https://doi.org/10.1007/s10440-006-9037-2)
