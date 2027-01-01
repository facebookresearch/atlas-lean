# The cross ratio is the unique Möbius transformation sending three points to $0$, $1$, $\infty$

Let $z_1, z_2, z_3$ be pairwise distinct points of the extended complex plane $\hat{\mathbb{C}}$. Their **cross ratio** with a point $z \in \hat{\mathbb{C}}$ is the value $T(z) = [z, z_1, z_2, z_3]$ of the map $T : \hat{\mathbb{C}} \to \hat{\mathbb{C}}$ given at the three marked points by

$$T(z_1) = 0, \qquad T(z_2) = 1, \qquad T(z_3) = \infty,$$

also when one of them is $\infty$, and for $z \notin \{z_1, z_2, z_3\}$ by

$$T(z) = \frac{(z - z_1)(z_2 - z_3)}{(z - z_3)(z_2 - z_1)},$$

where, if one of the four distinct points $z, z_1, z_2, z_3$ is $\infty$, the factor of the numerator and the factor of the denominator in which it occurs are omitted.

Then $T$ is a Möbius transformation of $\hat{\mathbb{C}}$, and every Möbius transformation $g$ of $\hat{\mathbb{C}}$ with $g(z_1) = 0$, $g(z_2) = 1$ and $g(z_3) = \infty$ equals $T$.

## Depends on

- [Extended complex plane](extended-complex-plane.md)
- [A Möbius transformation is a bijection of the extended complex plane](mobius-transformation-of-the-extended-plane.md)

## Proof depends on

- [Inverse of a Möbius transformation](inverse-of-a-mobius-transformation.md)
- [A Möbius transformation is a bijection of the extended complex plane](mobius-transformation-of-the-extended-plane.md)
- [Composition of Möbius transformations](composition-of-mobius-transformations.md)
- [The cross ratio with marked points $0$, $1$, and $\infty$ equals its input](cross-ratio-at-the-standard-triple.md)

## Expansion

The standard-triple evaluation supplies the last step of the uniqueness argument: if a Möbius transformation $g$ sends $z_1,z_2,z_3$ to $0,1,\infty$, respectively, Lebl’s cross-ratio invariance (§1.5, Proposition 1.5.1, p. 25) gives $[z,z_1,z_2,z_3]=[g(z),0,1,\infty]$, and the lemma evaluates this as $g(z)$. The proof still needs a dependency establishing complex-valued invariance in this convention and a verification that the defining formulas give a nondegenerate Möbius transformation for a finite marked triple and for each position of $\infty$ in the marked triple.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.2, Definition 3.2.8 and Proposition 3.2.10 with its proof, pp. 43–44; §3.6, Exercise 3.6.10.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=25), v1.10, §1.5, p. 25, opening cross-ratio formula, the four infinity conventions, Proposition 1.5.1 and the paragraph before Exercise 1.5.3. In Lebl’s ordering the normalizing map is $(z,z_2;z_1,z_3)$; invariance determines its value for every $z$ under any Möbius transformation with those three prescribed images. The proof of invariance is posed as an exercise in Exercise 1.5.1, p. 25.
- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/content/linear_fractional_transformations.html#section2), 2024 edition, ch. 6, “Cross Ratios,” opening equation and the factor-deletion rule before Example 2, stated there when one of the prescribed points $z_1, z_2, z_3$ is $\infty$. These use the order of factors displayed here; uniqueness for prescribed finite triples is posed as an exercise in the paragraph before Example 1.
