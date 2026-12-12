# The ring of a Boolean algebra

Let $L$ be a Boolean algebra with meet $\wedge$, join $\vee$ and complement $x\mapsto x^{\mathrm c}$. On the same set use meet for multiplication and symmetric difference for addition:

$$
xy=x\wedge y,\qquad x+y=(x\wedge y^{\mathrm c})\vee(x^{\mathrm c}\wedge y).
$$

With additive zero $\bot$, multiplicative identity $\top$, and additive inverse $-x=x$, these operations give a Boolean ring.

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter IV, §2, Theorem 2.3(a), pp. 123–124.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, (1.2), pp. 1–2, for the example of the subsets of a set with intersection and symmetric difference.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [BooleanAlgebra.toBooleanRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/BooleanRing.lean#L427 "BooleanAlgebra.toBooleanRing").
