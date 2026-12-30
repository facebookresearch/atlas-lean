# Monic irreducible annihilators are minimal polynomials

Let $F$ be a field and let $B$ be a nonzero associative $F$-algebra with identity. The ring $B$ need not be commutative. Take $x\in B$ and a monic irreducible polynomial $p\in F[T]$. If $p(x)=0$, then

$$
p=\operatorname{minpoly}_F(x),
$$

where $\operatorname{minpoly}_F(x)$ is the monic polynomial of least degree over $F$ vanishing at $x$. Evaluation uses the given map from $F$ into the center of $B$.

## Sources

- Mathlib, [`minpoly.eq_of_irreducible_of_monic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/Field.lean#L135-L140) in `Mathlib.FieldTheory.Minpoly.Field`.
