# Multiplication in a Boolean ring is commutative

Let $B$ be a Boolean ring with identity, without assuming that its multiplication commutes. The ring operations already give $B$ the structure of a commutative ring: $xy=yx$ for every $x,y\in B$.

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter IV, §2, Lemma 2.2, pp. 122–123, commutativity assertion.
- Thomas W. Judson, [*Abstract Algebra: Theory and Applications*](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/rings.xml#L2183-L2195), Rings, Exercise 28. Commutativity is posed as an exercise in the [edition dated 1 August 2024](https://judsonbooks.org/aata-files/aata-20240706.pdf), §16.7, Exercise 28, p. 208; the ring need not have an identity (§16.1).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [BooleanRing.toCommRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/BooleanRing.lean#L109 "BooleanRing.toCommRing").
