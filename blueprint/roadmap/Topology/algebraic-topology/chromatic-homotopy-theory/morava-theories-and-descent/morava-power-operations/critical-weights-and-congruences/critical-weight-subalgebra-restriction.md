# Critical weights detect T-stable subalgebras

Let M be a T-algebra and N⊂M a unital coefficient subalgebra. If the action carries T_m(N) into N for every critical weight m, it restricts uniquely to a T-algebra structure on N making the inclusion a T-algebra map.

## Proof sketch

Induct on weight at the input $N$. At weights 0 and 1, use the epimorphic ring and monad units and the unit identities for the action. For any larger regular weight, the epimorphic family consists of products of smaller weights and substitutions through proper divisors. The induction hypotheses, closure of $N$ under multiplication, and the monad action identities make each of these composites land in $N$. The composite to the cokernel of $N\hookrightarrow M$ is therefore zero on an epimorphic family, hence zero. This gives the required factorization on that weight. Combining the factors gives a map $T(N)\to N$; its algebra identities hold after the monomorphism to $M$, which also makes the restriction unique.

## Depends on

- [Regular and critical weights of a monad](regular-and-critical-weight.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 9.1 and proof, pp. 364–365 (arXiv v2 Proposition 9.2).
