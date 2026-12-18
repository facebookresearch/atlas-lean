# Boundary block for traces not fixed by initial data

On the wall $x=\mu t$ of the domain $t>0$, $x>\mu t$, order the components of a separated real hyperbolic system by speed, with the first $m$ speeds below $\mu$ and the remaining $n-m$ above $\mu$. Write $V_<,V_>$ for the corresponding trace vectors. For a constant real matrix $C=(C_<\;C_>)$, the boundary equation in these characteristic coordinates is $C_<V_<+C_>V_>=H(t)$ with $n-m$ scalar equations. Its last $n-m$ columns form the square matrix $C_>$. If this block is invertible, the boundary data and the already determined trace $V_<$ uniquely specify $V_>$. The number of rows alone does not guarantee this determination.

## Depends on

- [Components of a separated hyperbolic system](components-of-a-separated-hyperbolic-system.md)

## Proof depends on

- [Initial and wall data for separated characteristics](initial-and-wall-data-for-separated-characteristics.md)
- [Solution of a square system with invertible matrix](../../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/unique-solutions-of-square-linear-systems/mul-vec-eq-iff-inv-mul-vec.md): apply the square-system result to the unknown block after subtracting the known trace contribution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=105), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.8.4, boundary matrix and nondegeneracy condition following (2.8.4), p. 95, in the separated coordinates of (2.8.3), p. 94.
