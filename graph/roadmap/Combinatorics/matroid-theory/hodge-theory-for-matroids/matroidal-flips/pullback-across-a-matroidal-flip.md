# Pullback across a matroidal flip

Let $M$ be a loopless matroid of rank $r+1$ on a finite nonempty set $E$. Consider a matroidal flip from $P_-$ to $P_+=P_-\cup\{Z\}$ with center $Z$.

There is a unique graded ring homomorphism $\Phi_Z:A^*(M,P_-)\to A^*(M,P_+)$ fixing $x_F$ for each $F\in P_-$ and sending the element variables to

$$
x_i\longmapsto\begin{cases}x_i+x_Z & i\in Z,\\ x_i & i\notin Z.\end{cases}
$$

## Depends on

- [Matroidal flip at a maximal missing flat](matroidal-flip.md)
- [Chow ring of a matroid with an order filter](chow-ring-of-an-order-filter.md)

## Proof depends on

None.

## Sources

- K. Adiprasito, J. Huh and E. Katz, [*Hodge theory for combinatorial geometries*](https://annals.math.princeton.edu/wp-content/uploads/annals-v188-n2-p01-p.pdf), Annals of Mathematics 188 (2018), 381–452, Definition 6.1, p. 411 (variables), Definition 6.4, pp. 413–414 (flip), and Proposition 6.6, pp. 414–415 (homomorphism).
