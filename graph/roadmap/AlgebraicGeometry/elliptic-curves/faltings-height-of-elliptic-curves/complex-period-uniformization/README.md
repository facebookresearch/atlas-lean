# Complex uniformization by period lattices

- [The lattice spanned by a complex period pair](lattice-of-a-complex-period-pair.md)
- [The Weierstrass function of a period pair](weierstrass-function-of-a-period-pair.md)
- [Locally uniform summation of the Weierstrass function](local-uniform-sum-for-the-weierstrass-function.md)
- [Evenness of the Weierstrass function](evenness-of-the-weierstrass-function.md)
- [Lattice periods of the Weierstrass function](lattice-periods-of-the-weierstrass-function.md)
- [Differential equation of the Weierstrass function](differential-equation-of-the-weierstrass-function.md)
- [Reduction of a Weierstrass equation to short form](reduction-of-a-weierstrass-equation-to-short-form.md)
- [A short Weierstrass model of a pointed curve of genus one](short-model-of-a-pointed-genus-one-curve.md)
- [Pointed isomorphisms of short Weierstrass cubics](pointed-isomorphisms-of-short-weierstrass-cubics.md)
- [Base change of the Weierstrass j-invariant](base-change-of-the-weierstrass-j-invariant.md)
- [Invariance of the j-invariant under a Weierstrass variable change](variable-change-preserves-the-j-invariant.md)
- [Equal j-invariants give a variable change over a separably closed field](equal-j-invariants-give-a-weierstrass-variable-change.md)
- [The Weierstrass function has degree two on the complex torus](degree-two-of-the-weierstrass-function.md)
- [The j-invariant of the elliptic curve of a lattice](j-invariant-of-the-lattice-cubic.md)
- [The Weierstrass map as an isomorphism of complex Lie groups](weierstrass-map-as-a-complex-lie-isomorphism.md)
- [Pullback of the invariant differential by the Weierstrass map](differential-on-the-weierstrass-torus.md)
- [Complex Lie group isomorphisms of one-dimensional tori and homothety](isomorphism-of-complex-tori-and-homothety.md)
- [The j-invariant classifies elliptic curves in characteristic different from two and three](geometric-isomorphism-criterion-for-elliptic-curves.md)
- [Isomorphism classes of elliptic curves from complex lattices](classification-of-complex-lattice-curves.md)
- [Uniformization of a complex elliptic curve by a normalized period lattice](uniformization-by-a-normalized-period-lattice.md)

## Conventions and sources

The classical series away from the lattice is

$$
\wp_L(z)=\frac{1}{z^2}+\sum_{0\ne\lambda\in\Lambda}\left(\frac{1}{(z-\lambda)^2}-\frac{1}{\lambda^2}\right).
$$

At $0$, with $G_k(\Lambda)=\sum_{0\ne\lambda\in\Lambda}\lambda^{-k}$ for integral $k>2$, the Laurent expansion is

$$
\wp_L(z)=\frac{1}{z^2}+\sum_{n=1}^{\infty}(2n+1)G_{2n+2}(\Lambda)z^{2n},\qquad
0<|z|<\min_{0\ne\lambda\in\Lambda}|\lambda|.
$$

The coefficient of $z^{2n}$ is the $a_n$ of the [recurrence for the even Laurent coefficients](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/weierstrass-even-laurent-coefficient-rec.md) for $n\ge1$.

The total complex function and a meromorphic map to the sphere use different conventions at a pole. In the parametrization of the cubic it is the point at infinity that represents the zero class. The coordinates $X=\wp_L$, $Y=\wp'_L$ correspond to $x=X$, $y=Y/2$ on the short Weierstrass equation.

- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf#page=93), 2nd ed., World Scientific, 2021, author’s version, Chapter III, §2, Proposition 2.4, p. 88, for the series, and §3, Proposition 3.7, p. 95, for the value at zero.
- A. V. Sutherland, [*18.783 Elliptic Curves*, Lecture 14](https://math.mit.edu/classes/18.783/2025/LectureNotes14.pdf#page=11), MIT, Fall 2025, Definition 14.19, p. 8, and Theorem 14.28 and its proof, pp. 11–12, for the Eisenstein sums and the expansion at zero.
- A. V. Sutherland, [*18.783 Elliptic Curves*, Lecture 15](https://math.mit.edu/classes/18.783/2025/LectureNotes15.pdf#page=3), MIT, Fall 2025, Definition 15.2 and the comparison of equations, p. 3.
- Mathlib, [`PeriodPair`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L55-L79) for the generators and lattice, [`PeriodPair.weierstrassPExceptSeries_hasSum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L729-L734) for the general expansion with one summand omitted and [`PeriodPair.g₂`, `PeriodPair.g₃`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L940-L958) for the invariants.

## Historical references for the height formulas

- P. Deligne, [*Preuve des conjectures de Tate et de Shafarevitch [d’après G. Faltings]*](https://www.numdam.org/item/SB_1983-1984__26__25_0.pdf#page=5), Séminaire Bourbaki, exposé 616, Astérisque 121–122 (1985), 25–41, Exemple 1.4, p. 28, for the identification of an elliptic curve over $\mathbb Q$ with Néron differential after extension to $\mathbb C$ with $(\mathbb C/\Lambda,dz)$ and the equation $Y^2=4X^3-(c_4/12)X-c_6/216$; Remarque 1.5, p. 28, for the dependence of the modularly invariant expression there on $j$.
- J. H. Silverman, [*Heights and elliptic curves*](https://doi.org/10.1007/978-1-4613-8655-1_10), in G. Cornell and J. H. Silverman (eds.), *Arithmetic Geometry* (Storrs, 1984), Springer, 1986, 253–265, p. 254 (archimedean parameters and $j$), p. 255 (equation (3), parametrization and discriminant), p. 256 (differential) (not read; unverified).
- Further references attributed to Silverman, *Heights and elliptic curves*, p. 253 (not read; unverified): S. Lang, *Elliptic Functions* (1973) (not read; unverified); S. Lang, *Elliptic Curves: Diophantine Analysis* (1978) (not read; unverified); J. H. Silverman, *The Arithmetic of Elliptic Curves* (1986) (not read; unverified); J. Tate, [*The arithmetic of elliptic curves*](https://doi.org/10.1007/BF01389745), Invent. Math. 23 (1974), 179–206 (not read; unverified).
