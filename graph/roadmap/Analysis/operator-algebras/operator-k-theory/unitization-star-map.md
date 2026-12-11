# The map of unitizations induced by a star homomorphism

Let $R$ be a commutative star semiring. Let $A$ and $B$ be nonunital star
semirings with $R$-module structures. For each algebra, require the scalar
tower and scalar-commutation conditions for multiplication. Require that
the star operation on $B$ is compatible with the scalar involution.

For a nonunital $R$-linear star-algebra homomorphism $\varphi:A\to B$, the
induced unital star-algebra homomorphism is

$$
 \varphi^+:\operatorname{Unitization}(R,A)
       \longrightarrow\operatorname{Unitization}(R,B),
 \qquad (r,a)\longmapsto(r,\varphi(a)).
$$

This is $\operatorname{Unitization.starMap}(\varphi)$, constructed by the
unitization star-lift of the coefficient inclusion composed with
$\varphi$. It preserves the scalar coordinate and extends $\varphi$ on the
coefficient copy. No injectivity, surjectivity or norm equality is asserted
by this definition.

For possibly nonunital complex C-star algebras $A,B$, use $R=\mathbb C$
and the given coefficient norms and star operations. This is the forced
unitization map used by the relative $K_0$ and $K_1$ constructions. It needs
no group action.

## Sources

- Mathlib, [Unitization.starMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Unitization.lean#L822-L836).
