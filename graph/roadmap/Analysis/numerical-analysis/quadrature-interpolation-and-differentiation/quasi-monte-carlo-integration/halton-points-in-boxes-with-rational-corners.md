# Counting Halton points in boxes aligned with the bases

Let $b_1,\ldots,b_d\ge2$ be pairwise coprime integers and let $x_1,x_2,\ldots$ be the [Halton sequence](halton-sequence.md) in these bases. For $j=1,\ldots,d$ let $a_j\ge0$ and $0\le c_j<c_j'\le b_j^{a_j}$ be integers, and let

$$
J=\prod_{j=1}^d\bigl[c_jb_j^{-a_j},\,c_j'b_j^{-a_j}\bigr),\qquad\lambda(J)=\prod_{j=1}^d(c_j'-c_j)b_j^{-a_j}.
$$

For $n\ge1$ let $A_n(J)$ be the number of $i\in\{1,\ldots,n\}$ with $x_i\in J$. Then

$$
|A_n(J)-n\lambda(J)|\le\prod_{j=1}^d(c_j'-c_j),
$$

and $A_n(J)\le\prod_{j=1}^d(c_j'-c_j)$ if moreover $n<\prod_{j=1}^db_j^{a_j}$.

## Depends on

- [Halton sequence](halton-sequence.md)

## Proof depends on

- [Consecutive Halton points fill elementary boxes evenly](consecutive-halton-points-in-elementary-boxes.md)

## Sources

- H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited, *Mathematics and Computers in Simulation* 132 (2017), 236–256, [publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf): §2, Lemma 1, p. 3, in the case of Halton sequences.
