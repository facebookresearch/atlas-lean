# Orthogonal abelian subvariety and the addition isogeny

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
over a field, with a [polarization](../../rigidity-line-bundles-and-duality/polarization.md) given by an ample invertible sheaf $L$,
and $B$ an [abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md) of $A$ with inclusion
$i \colon B \hookrightarrow A$. Let $\varphi_L \colon A \to \hat A$ be the isogeny to the
[dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md) induced by $L$ and ${}^t i \colon \hat A \to
\hat B$ the dual of $i$. The **orthogonal abelian subvariety** $B^\perp$ of $B$ in $A$ is the
identity component of the kernel of ${}^t i \circ \varphi_L$. Then the addition morphism $B
\times B^\perp \to A$ is an [isogeny](../../isogenies-of-abelian-schemes.md) of degree

$$b \le \frac{h^0(B, L)\, h^0(B^\perp, L)}{h^0(A, L)} \le h^0(B, L)^2.$$

When the base field is $\mathbb{C}$, for every period $\omega \in \Omega_A$ there are $\omega_1 \in
\Omega_B$ and $\omega_2 \in \Omega_{B^\perp}$ with $b\, \omega = \omega_1 + \omega_2$, and the
tangent spaces $t_B$ and $t_{B^\perp}$ are orthogonal for the
[Riemann form](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md) of $L$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the construction of $B^\perp$ and the finiteness of $B \cap B^\perp$, so that the addition
  morphism is an isogeny: Gaudron and Rémond refer to D. Bertrand, *Duality on tori and
  multiplicative dependence relations*, J. Austral. Math. Soc. Ser. A 62 (1997), 198–216,
  Théorème 3, for this and for the bound on $b$. A complement of this kind is also a step of the
  proof of Poincaré's complete reducibility theorem, whose expansion has steps for the complement
  of an abelian subvariety, with the isogeny $B \times B' \to A$, and for $\varphi_L$ restricted to
  an abelian subvariety; an expansion of this node links those steps rather than restating them;
- the bound $b \le h^0(B, L)\, h^0(B^\perp, L) / h^0(A, L) \le h^0(B, L)^2$, which Gaudron and
  Rémond state with the reference to Bertrand only, the dimensions $h^0$ being computed by
  Riemann–Roch ([line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md),
  items 2 and 3);
- over $\mathbb{C}$, the decomposition $b\, \omega = \omega_1 + \omega_2$ of periods, which Gaudron
  and Rémond take from D. Masser and G. Wüstholz, *Periods and minimal abelian subvarieties*, Ann.
  of Math. 137 (1993), Lemme 1.4, and the orthogonality of $t_B$ and $t_{B^\perp}$ for the Riemann
  form, which they use in the proof of Proposition 4.3.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Quotient of an abelian variety by an abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md),
  for abelian subvarieties
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $\hat A$, $\varphi_L$ and ${}^t i$
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), for isogenies and their
  degree
- [The exponential and the lattice of periods of a complex abelian variety](../autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md),
  for the lattices of periods over $\mathbb{C}$
- [The Riemann form of an invertible sheaf on a complex abelian variety](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md),
  for the Riemann form over $\mathbb{C}$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  §2.2, p. 6 (with the references to Bertrand, Théorème 3, and to Masser and Wüstholz, Lemme
  1.4); the orthogonality of $t_B$ and $t_{B^\perp}$, proof of Proposition 4.3, p. 12.
