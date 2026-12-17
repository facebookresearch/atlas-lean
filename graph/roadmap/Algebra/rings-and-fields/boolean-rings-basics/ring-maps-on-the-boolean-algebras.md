# Boolean ring homomorphisms preserve meets, joins and bounds

Let $f:B\to C$ be a unital ring homomorphism between Boolean rings. The same function between their associated Boolean algebras is a bounded lattice homomorphism: it sends a meet to the meet of the images and a join to their join, and it takes the least and greatest elements to the respective bounds.

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter IV, §2, p. 126: the ring-to-algebra direction is posed as an exercise in Exercise 2 following Theorem 2.3.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingHom.asBoolAlg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/BooleanRing.lean#L316 "RingHom.asBoolAlg").
