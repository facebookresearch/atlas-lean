# The injectivity test for a descended semiring homomorphism

Let $f:R\to S$ be a unital homomorphism of semirings; the multiplication is not assumed associative or commutative. Let $C$ be a congruence on $R$ such that $C\subseteq K_f$, where $K_f=\{(x,y):f(x)=f(y)\}$. Then the map $\bar f:R/C\to S$ induced by $f$ satisfies

$$
 \bar f\text{ is injective}\quad\Longleftrightarrow\quad C=K_f.
$$

The equality on the right compares the entire relations. The map $f$ does not have to be onto.

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter II, Theorem 6.12, p. 46, for the exact-kernel factorization onto the image, and §6 Exercise 3, p. 50, for detecting injectivity by the equality relation. The pinned assertion tests a specified subrelation of the kernel.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingCon.lift_injective_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Congruence/Hom.lean#L209 "RingCon.lift_injective_iff").
