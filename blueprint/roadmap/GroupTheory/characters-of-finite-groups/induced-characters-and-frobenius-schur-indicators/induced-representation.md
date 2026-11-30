# Coinduced (induced) representation

Let $k$ be a semiring, $\varphi\colon G \to H$ a homomorphism of monoids and $(A, \rho)$ a representation of $G$ over $k$. The *coinduced representation* of $A$ along $\varphi$ is the $k$-module of functions

$$
\{ f\colon H \to A : f(\varphi(g)\, h) = \rho(g)\big(f(h)\big) \text{ for all } g \in G,\ h \in H \},
$$

with $H$ acting by right translation, $(h \cdot f)(h_1) = f(h_1 h)$.

For the inclusion $\varphi$ of a subgroup $G$ of a group $H$ this is the induced representation $\operatorname{Ind}_G^H A$ in the function model used by Etingof et al. Mathlib's `Representation.ind` is instead the tensor-product model $k[H] \otimes_{k[G]} A$; for a subgroup of finite index the two are isomorphic. If $x_1, \ldots, x_r$ represent the right cosets of a subgroup of finite index $r$, a function in it is determined by its values at $x_1, \ldots, x_r$, so its dimension is $r \dim A$ for finite-dimensional $A$ over a field.

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, version of January 10, 2011, <https://math.mit.edu/~etingof/replect.pdf>, Definition 4.28 and Remarks 4.29–4.30, pp. 54–55.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Representation.coind`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Coinduced.lean#L79 "Representation.coind").
