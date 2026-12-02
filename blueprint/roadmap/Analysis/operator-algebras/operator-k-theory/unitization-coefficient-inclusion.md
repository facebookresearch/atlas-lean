# Coefficient inclusion into a unitization

Let $R$ be a commutative semiring with an additive involution. Let $A$
be a nonunital semiring with a star operation and an $R$-module structure.
The unitization is the additive product $R\oplus A$, denoted
$A^+=\operatorname{Unitization}(R,A)$, with

$$

 (r,a)(s,b)=(rs,r\mathbin\bullet b+s\mathbin\bullet a+ab),\qquad (r,a)^*=(r^*,a^*).

$$

The coefficient inclusion, as a nonunital star-algebra homomorphism, is

$$

 \iota_A:A\longrightarrow A^+,\qquad a\longmapsto(0,a).

$$

This is the homomorphism $\operatorname{Unitization.inrNonUnitalStarAlgHom}(R,A)$.
Its multiplication, scalar and star preservation are the laws of this
homomorphism; injectivity and norm preservation are separate results.

For a possibly nonunital complex C-star algebra $B$, specialize
$R=\mathbb C$ and $A=B$. Then $B^+=\operatorname{Unitization}(\mathbb C,B)$,
and the same map is $b\mapsto(0,b)$. No group or action on $B$ is involved.

## Sources

- Mathlib, [Unitization.inrNonUnitalStarAlgHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Unitization.lean#L685-L692).
