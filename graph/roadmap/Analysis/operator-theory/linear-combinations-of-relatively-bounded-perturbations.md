# Linear combinations of relatively bounded perturbations

Fix a linear operator $A$ on a separable complex Hilbert space $H$. A linear operator $B$ is bounded relative to $A$ if $D(A)\subseteq D(B)$ and there are $a,b\ge0$ such that

$$\|Bu\|\le a\|Au\|+b\|u\|\qquad (u\in D(A)).$$

If $B_1,B_2$ are bounded relative to $A$, so is $\alpha_1 B_1+\alpha_2 B_2$ for arbitrary complex scalars. In particular, the restrictions of the relatively bounded operators to the fixed domain $D(A)$ form a vector space. More explicitly, any admissible pairs $(a_j,b_j)$ for the two summands give the admissible pair

$$\left(|\alpha_1|a_1+|\alpha_2|a_2,\ |\alpha_1|b_1+|\alpha_2|b_2\right)$$

for their combination. The relative bound is the **infimum** of admissible first coefficients, not a coefficient that must itself be admissible.

## Depends on

- [Sum of two partial semilinear maps](spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/operator-sum-on-the-common-domain.md): the algebraic sum acts on the intersection of the two operator domains, which contains the domain of the reference operator.
- [Hilbert space](../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): the estimates use the original Hilbert norm for both input and output; neither self-adjointness nor a resolvent assumption on the reference operator is needed.

## Proof depends on

- [Normed vector space](../banach-spaces/normed-spaces/normed-space.md): apply absolute homogeneity and the triangle inequality to $\alpha_1B_1u+\alpha_2B_2u$, then insert the two estimates for the same input $u$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=169), AMS Graduate Studies in Mathematics 157 (2014), §6.1, definition (6.1) and Lemma 6.1, p. 157. The source proves closure under linear combinations by the triangle inequality. The two constants displayed here record that argument for admissible pairs.
