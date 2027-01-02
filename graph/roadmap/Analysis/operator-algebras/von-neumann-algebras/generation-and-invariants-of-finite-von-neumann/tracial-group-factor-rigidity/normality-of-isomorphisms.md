# The projection test for normality of an isomorphism

Let $M$ and $N$ be concrete von Neumann algebras on complex Hilbert spaces. Let $\Phi:M\to N$ be a complex-linear unital $*$-algebra isomorphism. The following conditions are equivalent:

- $\Phi$ is normal: it takes each least upper bound of a nonempty norm-bounded upward directed set of self-adjoint elements to the least upper bound of the image in the self-adjoint part of $N$. Here $x\leq y$ means that $y-x=b^*b$ for some element $b$ of the algebra, and directed means that any two members have a common upper bound in the set.
- For every family $(p_i)_{i\in I}$ of projections in $M$, including the empty family,

    $$
    \Phi\left(\bigvee_{i\in I}p_i\right)=\bigvee_{i\in I}\Phi(p_i),
    $$

    where both joins are in the projection orders $p\leq q$ defined by $pq=p$.

The same test applies to $\Phi^{-1}:N\to M$. No traces are specified in this criterion.

## Depends on

- [Concrete von Neumann algebra](../../concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md)
- [Suprema of projections in a von Neumann algebra](projection-suprema.md)
- [Least upper bound of a subset](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Star projection](../../../../../Algebra/not-yet-classified/projection/star-projection.md)

## Proof depends on

- [Images of star projections under homomorphisms](../../../../../Algebra/not-yet-classified/projection/map.md)

## Sources

- C. Heunen and M. L. Reyes, [*Active lattices determine AW$^*$-algebras*](https://arxiv.org/abs/1212.5778v3), Journal of Mathematical Analysis and Applications 416 (2014), 289–313, Lemma 2.2(b) and the paragraph on von Neumann algebras following it, pp. 4–5 of arXiv:1212.5778v3. The criterion there holds for $*$-homomorphisms; here it is used only for isomorphisms.
- A. A. Westerbaan, [*The Category of Von Neumann Algebras*](https://arxiv.org/abs/1804.02203v2), Radboud University Nijmegen, doctoral thesis (2019), §§25 I, 44 XV and the proof of 48 VI in arXiv:1804.02203v2, for positivity, the directed-supremum definition of normality and the order-isomorphism argument.
