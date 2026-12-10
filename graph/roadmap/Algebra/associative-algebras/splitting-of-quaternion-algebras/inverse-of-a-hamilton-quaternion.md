# Inversion of Hamilton quaternions over an ordered field

Let $F$ be a linearly ordered field with its compatible strict ring order. The Hamilton quaternion algebra has basis $1,i,j,k$ with $i^2=j^2=-1$ and $k=ij=-ji$. Write $N_H(q)$ for the sum of the squares of the four coordinates and $\overline q$ for the standard conjugate. The inverse operation is

$$ q^{-1}=N_H(q)^{-1}\,\overline q.$$

On the right the inverse is taken in $F$ and the scalar acts on the quaternion. The operation is total with $0^{-1}=0$; assigning zero a value does not make it a unit.

## Sources

- Keith Conrad, *Quaternion Algebras*, PDF dated 3 February 2025, <https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf>, §2, p. 2, inverse calculation following (2.3), for nonzero real quaternions. The pinned operation allows every linearly ordered field and includes a value at zero.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Quaternion.instInv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Quaternion.lean#L1149 "Quaternion.instInv").
