# The constant parameter of a split two-fold Pfister form lies in the Artin–Schreier class of the splitting constant

Take a perfect field $F$ of characteristic two and put $K=F((t))$. Write $\wp(F)=\{u^2+u:u\in F\}$. In characteristic two, write $[1,a]$ for the binary quadratic form $(x,y)\mapsto x^2+xy+ay^2$, and $t[1,a]$ for $(x,y)\mapsto t(x^2+xy+ay^2)$. Let $c\in F\setminus\wp(F)$ and put $L=K(\alpha)$ with $\alpha^2+\alpha=c$.

**Lemma.** Let $a\in F$. Suppose the quadratic form $[1,a]\perp t[1,a]$ on $K^4$, the two summands using disjoint pairs of variables, is anisotropic over $K$, and that its scalar extension to $L$ is hyperbolic. Then $a+c\in\wp(F)$.

Equivalently, $a$ and $c$ have the same class in the additive quotient $F/\wp(F)$.

## Depends on

- [Perfect field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md): the coefficient field $F$ is perfect.
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md): $F$ has characteristic two.
- $K$ consists of formal Laurent series with coefficients in $F$ and integer exponents bounded below (`LaurentSeries`).
- [The Artin–Schreier map](../../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/artin-schreier-map.md) in characteristic two sends $u$ to $u^2+u$; [An Artin–Schreier polynomial splits or is irreducible](../../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/additive-hilbert-s-theorem-90/irreducibility-or-complete-splitting.md) gives a separable quadratic extension of $F$ for $c\notin\wp(F)$, and $L$ adjoins the same constant root to $K$.
- [Anisotropy is invariant under isometry](../../../../LinearAlgebra/bilinear-and-quadratic-forms/isometries-of-quadratic-forms/anisotropic-iff.md) uses the relevant notions: anisotropy means that only the zero vector has value zero, and an isometry is a linear bijection preserving the quadratic values.
- Scalar extension leaves the coefficients of a form unchanged and allows vectors over the larger field. For the orthogonal sum, [Evaluating an orthogonal sum of systems of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/systems-of-quadratic-forms/system-orthogonal-sum-apply.md) with a singleton index gives $(q\perp r)(v,w)=q(v)+r(w)$. In dimension four, hyperbolicity means isometry to the orthogonal sum of two planes $(x,y)\mapsto xy$ (v3, pp. 3–4).

## Proof depends on

- [The leading term of a Laurent series](../../../rings-and-fields/levels-and-pythagoras-numbers/laurent-leading-term.md) defines the $t$-adic order $v_t$ over $F$ and over the quadratic extension $F(\alpha)$; the proof uses $v_t(fg)=v_t(f)+v_t(g)$, and $v_t(f+g)=\min(v_t(f),v_t(g))$ when the two orders differ.
- A binary form $[1,d]$ over a field $E$ of characteristic two is isotropic exactly when $d\in\wp(E)$.
- A hyperbolic form of dimension four is isotropic.

## Expansion

- Formalize the Artin–Schreier class lemma for anisotropic forms $[1,a]\perp t[1,a]$ with a constant parameter.

## Sources

- Derived here. The proof of Theorem 6.8 in Adam Chapman, Andrew Dolphin and Ahmed Laghribi, *Total linkage of quaternion algebras and Pfister forms in characteristic two*, J. Pure Appl. Algebra 220 (2016), no. 11, 3676–3691, DOI 10.1016/j.jpaa.2016.05.006, reaches the same conclusion for the representative given by its Proposition 6.6 by another route, through Proposition 3.1; locators in arXiv:1403.6682v3 ([abstract page](https://arxiv.org/abs/1403.6682)): Proposition 3.1, p. 5; Theorem 6.8 and its proof, pp. 14–15.
