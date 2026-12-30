# Pixton's generalized Faber–Zagier relations in Chow

Let $g,n,d$ be nonnegative integers with $2g-2+n>0$, and let $\mathbf a=(a_1,\ldots,a_n)\in\{0,1\}^n$. Write $\mathcal S_{g,n}^d$ for the codimension-$d$ part of the rational strata algebra of $\overline{\mathcal M}_{g,n}$, and let $\rho:\mathcal S_{g,n}\to R^*(\overline{\mathcal M}_{g,n})$ send a formal decorated graph to its gluing pushforward in the rational Chow tautological ring. Let $P_{g,n}^d(\mathbf a)\in\mathcal S_{g,n}^d$ be the codimension-$d$ part of [Pixton's parity-decorated strata sum](pixton-parity-decorated-strata-sum.md).

If $3d>g-1+\sum_{i=1}^n a_i$, then

$$
\rho\bigl(P_{g,n}^d(\mathbf a)\bigr)=0\quad\text{in }R^d(\overline{\mathcal M}_{g,n})\subseteq A^d(\overline{\mathcal M}_{g,n};\mathbb Q).
$$

The assertion includes $n=0$, when the tuple is empty and the sum of its entries is zero. The cycle class of the Chow relation is zero in $H^{2d}(\overline{\mathcal M}_{g,n};\mathbb Q)$.

## Depends on

- [The tautological ring of the moduli space of stable curves](tautological-ring-of-mbar-gn.md)
- [Pixton's parity-decorated strata sum](pixton-parity-decorated-strata-sum.md)

## Proof depends on

- [The pole criterion for the reconstructed Chow class](pole-degree-for-chow-reconstruction.md)
- [Parity formula for the reconstructed strata sum](parity-formula-for-reconstructed-strata-sum.md)

## Proof

The pole criterion gives $\rho(U_{g,n}^d(\mathbf a;1))=0$ for the specialization at $\phi=1$ of the codimension-$d$ reconstructed strata expression. The parity formula identifies that specialization in the strata algebra with $2^gP_{g,n}^d(\mathbf a)$. Divide by $2^g$ over $\mathbb Q$. The cohomological assertion follows by applying the cycle class map.

## Sources

- F. Janda, *Relations on $\overline{\mathcal M}_{g,n}$ via equivariant Gromov–Witten theory of $\mathbb P^1$*, Algebr. Geom. 4 (2017), [published article](https://content.algebraicgeometry.nl/2017-3/2017-3-018.pdf), Theorem 1.1, p. 313, and §§3.5–3.6, pp. 322–324.
