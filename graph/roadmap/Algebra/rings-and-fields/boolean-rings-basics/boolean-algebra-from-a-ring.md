# The Boolean algebra of a Boolean ring

For a Boolean ring $B$, the following operations on the elements of $B$ define a Boolean algebra:

$$
x\wedge y=xy,\qquad x\vee y=x+y+xy,\qquad x^{\mathrm c}=1+x.
$$

Its least and greatest elements are the ring elements $0$ and $1$, respectively. The order is the lattice order: $x\leq y$ means $x\vee y=y$.

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter IV, §2, Theorem 2.3(b), statement p. 123 and proof pp. 124–125.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [BooleanRing.toBooleanAlgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/BooleanRing.lean#L233 "BooleanRing.toBooleanAlgebra").
