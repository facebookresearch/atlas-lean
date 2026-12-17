# Orthogonal abelian subvariety and the addition isogeny

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
over a field of characteristic zero, with a [polarization](../../rigidity-line-bundles-and-duality/polarization.md) given by an ample invertible sheaf $L$,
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

- Use the linked complete-reducibility steps for the restriction of the polarization and the complement argument. Justify that the identity component of $\ker({}^t i\circ\varphi_L)$ gives the specific complement $B^\perp$, with $B\cap B^\perp$ finite and addition an isogeny. Gaudron and Rémond define the kernel construction in §2.2 and refer to D. Bertrand, *Duality on tori and multiplicative dependence relations*, J. Austral. Math. Soc. Ser. A 62 (1997), 198–216, Théorème 3, for the isogeny.
- Establish both inequalities $b\le h^0(B,L)h^0(B^\perp,L)/h^0(A,L)\le h^0(B,L)^2$. Gaudron and Rémond cite D. Bertrand, *Duality on tori and multiplicative dependence relations*, J. Austral. Math. Soc. Ser. A 62 (1997), 198–216, Théorème 3, for the bound; Riemann–Roch ([line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), items 2 and 3) supplies the section dimensions, not the inequalities.
- Over $\mathbb{C}$, the linked period-decomposition lemma gives $b\omega=\omega_1+\omega_2$. Justify separately that the tangent spaces $t_B$ and $t_{B^\perp}$ are orthogonal for the Riemann form of $L$; this is used without proof in Proposition 4.3, p. 12.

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

## Proof depends on

- [$\phi_L$ on an abelian subvariety](../complete-reducibility/phi-l-on-an-abelian-subvariety.md)
- [Complement of an abelian subvariety](../complete-reducibility/complement-of-an-abelian-subvariety.md)
- [Period decomposition under the orthogonal addition isogeny](periods-of-orthogonal-addition.md)

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  §2.2, p. 6 (with the references to Bertrand, Théorème 3, and to Masser and Wüstholz, Lemme
  1.4); the orthogonality of $t_B$ and $t_{B^\perp}$, proof of Proposition 4.3, p. 12.
