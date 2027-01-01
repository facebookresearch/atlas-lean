# A constant Artin–Schreier splitting field determines an anisotropic two-fold Pfister form

Take a perfect field $F$ of characteristic two and put $K=F((t))$. Write $\wp(F)=\{u^2+u:u\in F\}$. In characteristic two, write $[1,a]$ for $(x,y)\mapsto x^2+xy+ay^2$. A quadratic two-fold Pfister form over $K$ is a form isometric to $[1,a]\perp b[1,a]$ for some $a\in K$ and $b\in K^\times$; the two summands use disjoint pairs of variables.

**Theorem.** Let $\pi$ and $\pi'$ be anisotropic quadratic two-fold Pfister forms over $K$. Suppose there is a $c\in F\setminus\wp(F)$ such that, for $L=K(\alpha)$ with $\alpha^2+\alpha=c$, both scalar extensions $\pi_L$ and $\pi'_L$ are hyperbolic. Then $\pi$ is isometric to $\pi'$ over $K$.

It is the coefficient field $F$, not just $K$, that supplies the Artin–Schreier parameter $c$. The hypothesis is not merely that the forms share some separable quadratic splitting field of $K$ (Remark 6.10).

**Quaternion consequence.** If two quaternion division algebras over $K$ both become split over such an $L$, they are isomorphic as $K$-algebras. Indeed, their reduced norms are anisotropic quadratic two-fold Pfister forms, and Proposition 6.1 identifies split quaternion algebras with hyperbolic norms and identifies algebra isomorphism with isometry of the norms.

## Depends on

- [Perfect field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md): the coefficient field $F$ is perfect.
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md): $F$ has characteristic two.
- $K$ consists of formal Laurent series with coefficients in $F$ and integer exponents bounded below (`LaurentSeries`).
- [The Artin–Schreier map](../../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/artin-schreier-map.md) in characteristic two sends $u$ to $u^2+u$; [An Artin–Schreier polynomial splits or is irreducible](../../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/irreducibility-or-complete-splitting.md) gives a separable quadratic extension of $F$ for $c\notin\wp(F)$, and $L$ adjoins the same constant root to $K$.
- [Anisotropy is invariant under isometry](../../../../LinearAlgebra/bilinear-and-quadratic-forms/isometries-of-quadratic-forms/anisotropic-iff.md) uses the relevant notions: anisotropy means that only the zero vector has value zero, and an isometry is a linear bijection preserving the quadratic values.
- Scalar extension leaves the coefficients of a form unchanged and allows vectors over the larger field. For the orthogonal sums here, [Evaluating an orthogonal sum of systems of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/systems-of-quadratic-forms/system-orthogonal-sum-apply.md) with a singleton index gives $(q\perp r)(v,w)=q(v)+r(w)$. In dimension four, hyperbolicity means isometry to the orthogonal sum of two planes $(x,y)\mapsto xy$ (v3, pp. 3–4).
- Here a quaternion algebra means a four-dimensional central simple algebra, and splitting over $L$ means that its scalar extension is isomorphic to $M_2(L)$; its reduced norm is the characteristic-two quadratic form used in the consequence (v3, §6.1, p. 12).

## Proof depends on

- Proposition 6.6 gives representatives $[1,a]\perp t[1,a]$ and $[1,b]\perp t[1,b]$ with $a,b\in F$ (v3, p. 14); see [Two-fold Pfister forms over a Laurent series field have constant representatives](constant-representatives-of-two-fold-pfister-forms.md).
- For each representative, Proposition 3.1 and the residue-form argument in the proof imply that $[1,a+c]$ or $[1,a]$ is isotropic over $F$; anisotropy excludes the latter, so $a+c\in\wp(F)$, and likewise $b+c\in\wp(F)$ (v3, pp. 5, 15); see [The constant parameter of a split two-fold Pfister form lies in the Artin–Schreier class of the splitting constant](constant-splitting-fixes-the-artin-schreier-class.md).
- The common Artin–Schreier class gives similar binary forms $[1,a]$ and $[1,b]$ representing $1$, so Lemma 2.1 gives an isometry, which on both summands yields the isometry over $K$ (v3, pp. 3, 15; see [Scaling a quadratic isometry](../../../../LinearAlgebra/bilinear-and-quadratic-forms/isometries-of-quadratic-forms/smul.md)).
- [Shifting the parameter of a characteristic-two binary form by an Artin–Schreier value](../../../../LinearAlgebra/bilinear-and-quadratic-forms/isometries-of-quadratic-forms/artin-schreier-shift-of-a-binary-form.md)
- [The reduced norm detects splitting and isomorphism of quaternion algebras in characteristic two](../characteristic-two-quaternion-norm-forms.md), for the quaternion consequence.

## Expansion

Formalize the constant-parameter implication of Theorem 6.8 and transport it to quaternion division algebras by Proposition 6.1.

State on a page that the reduced norm of $Q_L$ is the scalar extension to $L$ of the reduced norm of $Q$, and link it here for the quaternion consequence; the source leaves the translation of its Pfister-form results to quaternion algebras through Proposition 6.1 to the reader (p. 13).

## Sources

- Adam Chapman, Andrew Dolphin and Ahmed Laghribi, [*Total linkage of quaternion algebras and Pfister forms in characteristic two*](https://doi.org/10.1016/j.jpaa.2016.05.006), J. Pure Appl. Algebra 220 (2016), no. 11, 3676–3691. Locators refer to [arXiv:1403.6682v3](https://arxiv.org/abs/1403.6682v3): quadratic forms, hyperbolicity, Lemma 2.1 and Pfister forms, pp. 3–4; Proposition 3.1, p. 5; §6.1 and Proposition 6.1, p. 12; Proposition 6.6, Theorem 6.8 and its proof, pp. 14–15; Remark 6.10, p. 15.
