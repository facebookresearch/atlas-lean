# The inverse operation on Hamilton quaternions over a field

Let $F$ be a field. The Hamilton quaternion algebra over $F$ has basis $1,i,j,k$ with $i^2=j^2=-1$ and $k=ij=-ji$. For $q=x_0+x_1i+x_2j+x_3k$, write $N_H(q)=x_0^2+x_1^2+x_2^2+x_3^2$ and let $\overline q$ denote its standard conjugate. The total inverse operation is

$$q^{-1}=N_H(q)^{-1}\,\overline q.$$

The scalar inverse is taken in $F$, with $0^{-1}=0$. Thus the operation returns zero when $N_H(q)=0$; its definition does not assert that every nonzero quaternion is a unit.

## Sources

- Keith Conrad, *Quaternion Algebras*, PDF dated 3 February 2025, <https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf>, §2, p. 2, inverse calculation following (2.3), for nonzero real quaternions. Conrad gives the multiplicative inverse for nonzero real quaternions; the pinned definition gives a total operation over an arbitrary field.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Quaternion.instInv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Quaternion.lean#L1149 "Quaternion.instInv").
