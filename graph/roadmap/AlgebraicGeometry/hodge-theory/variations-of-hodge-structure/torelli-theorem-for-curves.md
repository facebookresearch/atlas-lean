# Torelli theorem for smooth projective curves

Two smooth connected complex projective curves of genus $g \ge 1$ are isomorphic if and only if their principally polarized Jacobians are isomorphic, equivalently if and only if their weight-$1$ integral Hodge structures $H^1(C, \mathbb{Z})$ are isomorphic as polarized Hodge structures.

Let $C$ be a smooth connected complex projective curve of genus $g \ge 1$. Its first integral cohomology $H^1(C, \mathbb{Z}) \cong \mathbb{Z}^{2g}$ carries a pure polarized integral Hodge structure of weight $1$ with Hodge numbers $h^{1,0} = h^{0,1} = g$ and unimodular skew-symmetric polarization $Q(\alpha, \beta) = \int_C \alpha \wedge \beta$. Equivalently, the complex torus

$$J(C) = H^0(C, \Omega^1_C)^* / H_1(C, \mathbb{Z}) \cong H^1(C, \mathcal{O}_C) / H^1(C, \mathbb{Z})$$

is a principally polarized abelian variety of dimension $g$ whose principal polarization $\Theta_C \in \mathrm{NS}(J(C))$ is the class of the Riemann theta divisor $W_{g-1} \subset J(C)$.

**Global Torelli theorem (Torelli 1913; Andreotti 1958; Matsusaka 1958).** Let $C_1$ and $C_2$ be smooth connected complex projective curves of genus $g \ge 1$. If there exists an isomorphism of principally polarized abelian varieties $\psi : (J(C_1), \Theta_{C_1}) \xrightarrow{\sim} (J(C_2), \Theta_{C_2})$ (equivalently, an isomorphism of polarized weight-$1$ integral Hodge structures $(H^1(C_2, \mathbb{Z}), Q_2) \xrightarrow{\sim} (H^1(C_1, \mathbb{Z}), Q_1)$), then $C_1 \cong C_2$. Moreover, when $g \ge 2$, every isomorphism $\psi : (J(C_1), \Theta_{C_1}) \xrightarrow{\sim} (J(C_2), \Theta_{C_2})$ equals $\varepsilon f_*$ for a sign $\varepsilon \in \{\pm 1\}$ and an isomorphism $f : C_1 \xrightarrow{\sim} C_2$; for a given sign $\varepsilon$, $f$ is unique, and the pair $(f, \varepsilon)$ is unique if and only if $C_1$ is non-hyperelliptic (when $C_1$ is hyperelliptic with involution $\iota$, $(f \circ \iota)_* = -f_*$).

## Depends on

- [Polarized Hodge structures](../kahler-hodge-theory/polarized-hodge-structures.md)
- [Period map and Griffiths infinitesimal period relation](period-map-and-infinitesimal-period-relation.md)
- [Jacobian of a compact Riemann surface](../../algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/jacobian.md)
- [Polarization](../../abelian-varieties/rigidity-line-bundles-and-duality/polarization.md)

## Proof depends on

- [Polarized Hodge structures](../kahler-hodge-theory/polarized-hodge-structures.md)
- [Period map and Griffiths infinitesimal period relation](period-map-and-infinitesimal-period-relation.md)
- [Jacobian of a compact Riemann surface](../../algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/jacobian.md)
- [Polarization](../../abelian-varieties/rigidity-line-bundles-and-duality/polarization.md)

## Sources

- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 2, §7, pp. 359–361.
- C. Birkenhake and H. Lange, [*Complex Abelian Varieties*](https://doi.org/10.1007/978-3-662-06307-1), 2nd ed., Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, §11.1, Theorem 11.1.7.
- A. Andreotti, *On a theorem of Torelli*, [Amer. J. Math. 80 (1958), 801–828](https://doi.org/10.2307/2372835), Theorem.
