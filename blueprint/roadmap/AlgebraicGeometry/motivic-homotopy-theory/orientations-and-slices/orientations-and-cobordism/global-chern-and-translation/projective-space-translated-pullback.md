# Translated pullback on products of projective spaces and their line bundles

Let $Y$ be a product of projective spaces over a characteristic-zero field $k$ or the total space of an external tensor product of powers of their tautological line bundles, with section $s$ and translation group $G$ as in the translation data below. Let $i:Z\to Y$ be a morphism from a smooth quasi-projective $k$-scheme, transverse to $s$ and of pure codimension $c$. The translated generator assignment defines an $\omega_*(k)$-linear map $i^*:\omega_*(Y)\to\omega_{*-c}(Z)$. For every globally generated line bundle $L$ on $Y$, it satisfies $i^*\widetilde c_1(L)=\widetilde c_1(i^*L)i^*$.

## Proof sketch

For a projective double-point cobordism over $Y\times\mathbb P^1$, choose one translate good for the total space over $Y\times\mathbb P^1$, and for the regular fibre, the two special components and their intersection over $Y$. The pullback still has a regular fibre and two smooth, transverse special components with the expected intersection. If the original components are $A,B'$ with intersection $D$, then the line bundle $\mathcal O(A)|_D$ from the original total space pulls back to the corresponding line bundle on the new intersection: both are restrictions of the same Cartier-divisor equation after transverse base change. Consequently the projective bundle $\mathbb P_D(\mathcal O_D\oplus\mathcal O(A)|_D)$ also pulls back, including its map to the base. The translated generator classes therefore satisfy the pulled-back double-point relation. Products with a smooth projective $k$-scheme commute with these fibre products, which gives the coefficient linearity.

Choose a section of $L$ with transverse pullback on $W$ and take $g$ good for both $W$ and its zero divisor. On the generator $[W\to Y]$, put $T=Z\times_{g\cdot i,Y}W$. The divisor on $T$ is the base change of the divisor on $W$ and is smooth of the expected dimension (or empty). It can therefore be used to evaluate the Chern operator for $(g\cdot i)^*L$ on $[T\to Z]$. To identify this bundle with $i^*L$, restrict the action on $i$ to the open part of the affine line from the identity to $g$ that lies in $G$. A line bundle on that open times $Z$ extends to $\mathbb A^1_Z$ by closing a divisor on each regular component. On $\mathbb A^1_Z$ every line bundle is pulled back from $Z$: flat pullback is surjective on codimension-one Chow groups, which identify with Picard groups here. Its restrictions at the two endpoints thus give the same Picard class.

## Depends on

- [Translation data on products of projective spaces and their line bundles](projective-space-translation-datum.md)
- [Translated generators over products of projective spaces and their line bundles](projective-space-translated-generators.md)
- [Descent of global double-point Chern operators](double-point-global-chern-well-defined.md)

## Proof depends on

- [Double-point degenerations](../double-point-degeneration.md)
- [Extension of a line bundle on a regular scheme](../../../../birational-geometry/blow-ups-and-modifications/line-bundle-extension-on-a-regular-scheme.md)

## Sources

- Levine–Pandharipande, “Algebraic cobordism revisited,” [*Inventiones mathematicae* 176 (2009), 63–130](https://doi.org/10.1007/s00222-008-0160-8). The [journal-form author copy](https://people.math.ethz.ch/~rahul/acrj.pdf), Proposition 6.2 and Lemma 6.3, pp. 29–30, proves descent and Chern compatibility; § 6.3, pp. 30–31, applies the pullback to these targets. The correction bundle and relation are in § 0.2–0.3, (0.3)–(0.5).
- The Stacks Project, Tag 0BE9 ([pinned Divisors chapter](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/divisors.tex)), for Picard and divisor classes on a regular scheme; Tag 02TS ([pinned Chow Homology and Chern Classes chapter](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/chow.tex#L5648-L5660)), for surjectivity of flat pullback along the affine-line projection.
