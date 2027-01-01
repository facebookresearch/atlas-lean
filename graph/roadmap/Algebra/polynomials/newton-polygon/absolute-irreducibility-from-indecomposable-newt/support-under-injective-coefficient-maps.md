# Support under an injective coefficient map

Let $R$ and $S$ be commutative semirings with identity and let $\iota:R\to S$ be an
injective homomorphism preserving the identity. Let $I$ be any set of variables and let
$f\in R[X_i\mid i\in I]$. Write $\iota_*f$ for the polynomial over $S$ obtained by
applying $\iota$ to each coefficient and leaving the variables fixed. Then

$$
\operatorname{supp}(\iota_*f)=\operatorname{supp}(f).
$$

The support is the finite set of exponent vectors with nonzero coefficient. Each such
vector is a function $I\to\mathbb N$ vanishing off a finite set. The zero polynomial has
empty support. When $I$ is empty, the only possible exponent vector is the empty function.

## Sources

- Mathlib, `MvPolynomial.support_map_of_injective`.
