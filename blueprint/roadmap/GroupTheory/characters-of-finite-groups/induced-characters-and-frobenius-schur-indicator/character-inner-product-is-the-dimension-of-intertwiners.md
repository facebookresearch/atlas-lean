# The inner product of two characters is the dimension of the intertwiners

Let $G$ be a finite group and $k$ a field in which $|G|$ is invertible, and let $\rho$ and $\sigma$ be representations of $G$ on finite-dimensional $k$-vector spaces with characters $\chi_\rho$ and $\chi_\sigma$. Then

$$
\frac{1}{|G|} \sum_{g \in G} \chi_\sigma(g)\, \chi_\rho(g^{-1}) = \dim_k \operatorname{Hom}_G(\rho, \sigma),
$$

the dimension, read in $k$, of the space of $G$-equivariant linear maps from the space of $\rho$ to the space of $\sigma$.

Not part of the statement: over $\mathbb{C}$, where $\chi_\rho(g^{-1}) = \overline{\chi_\rho(g)}$, the left side is the Hermitian inner product of $\chi_\sigma$ and $\chi_\rho$ (Etingof et al., proof of Theorem 3.8).

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, version of January 10, 2011, <https://math.mit.edu/~etingof/replect.pdf>, Theorem 3.8, p. 37 (over $\mathbb{C}$; the general field follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Representation.card_inv_mul_sum_char_mul_char_eq_finrank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Character.lean#L125 "Representation.card_inv_mul_sum_char_mul_char_eq_finrank").
