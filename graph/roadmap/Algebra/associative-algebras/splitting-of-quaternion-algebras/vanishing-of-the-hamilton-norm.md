# Vanishing of the Hamilton norm over an ordered ring

Let $R$ be a commutative ring with identity and a linear order such that $0<1$, translation preserves strict inequalities, and the product of two positive elements is positive. The Hamilton quaternion algebra has basis $1,i,j,k$ with $i^2=j^2=-1$ and $k=ij=-ji$. For any $q=x_0+x_1i+x_2j+x_3k$, the Hamilton norm $N_H(q)=x_0^2+x_1^2+x_2^2+x_3^2$ satisfies

$$N_H(q)=0\quad\Longleftrightarrow\quad q=0.$$

The coefficient ring need not be a field.

## Sources

- Keith Conrad, *Quaternion Algebras*, PDF dated 3 February 2025, <https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf>, §2, p. 2, the norm formula and positivity for nonzero real quaternions around equation (2.3). The stated strict ordered-ring generality is not in that passage.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Quaternion.normSq_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Quaternion.lean#L1071 "Quaternion.normSq_eq_zero").
