# Two-fold Pfister forms over a Laurent series field have constant representatives

Take a perfect field $F$ of characteristic two and put $K=F((t))$. In characteristic two, write $[1,a]$ for the binary quadratic form $(x,y)\mapsto x^2+xy+ay^2$, and $b[1,a]$ for $(x,y)\mapsto b(x^2+xy+ay^2)$. A quadratic two-fold Pfister form over $K$ is a form isometric to $[1,a]\perp b[1,a]$ for some $a\in K$ and $b\in K^\times$; the two summands use disjoint pairs of variables.

**Proposition.** Every quadratic two-fold Pfister form over $K$ is isometric over $K$ to $[1,a]\perp t[1,a]$ for some constant $a\in F$.

The parameter $a$ is taken in the coefficient field $F$, and the scaling factor of the second summand is the variable $t$ itself. No anisotropy is assumed: isotropic forms are included.

## Depends on

- [Perfect field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md): the coefficient field $F$ is perfect; in characteristic two this means that every element of $F$ is a square.
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md): $F$ has characteristic two.
- $K$ consists of formal Laurent series with coefficients in $F$ and integer exponents bounded below (`LaurentSeries`).
- [Anisotropy is invariant under isometry](../../../../LinearAlgebra/bilinear-and-quadratic-forms/isometries-of-quadratic-forms/anisotropic-iff.md) uses the notion of isometry: a linear bijection preserving the quadratic values.
- [Evaluating an orthogonal sum of systems of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/systems-of-quadratic-forms/system-orthogonal-sum-apply.md) with a singleton index gives $(q\perp r)(v,w)=q(v)+r(w)$.

## Proof depends on

- Quaternion normal form: for a perfect field $F$ of characteristic two and $K=F((t))$, every quaternion $K$-algebra is isomorphic to a symbol $[a,t)$ for some $a\in F$.
- Every quadratic two-fold Pfister form over $K$ is isometric to the reduced norm of some quaternion algebra over $K$ (§6.1, p. 12, through its Clifford algebra).
- [The reduced norm detects splitting and isomorphism of quaternion algebras in characteristic two](../characteristic-two-quaternion-norm-forms.md): isomorphic quaternion algebras have isometric reduced norms.
- The characteristic-two quaternion symbol $[a,b)$, with $a\in K$ and $b\in K^\times$, with generators $i$ and $j$ satisfying $i^2+i=a$, $j^2=b$ and $ji=(i+1)j$, has reduced norm isometric to $[1,a]\perp b[1,a]$.

## Sources

- Adam Chapman, Andrew Dolphin and Ahmed Laghribi, *Total linkage of quaternion algebras and Pfister forms in characteristic two*, J. Pure Appl. Algebra 220 (2016), no. 11, 3676–3691, DOI 10.1016/j.jpaa.2016.05.006. Locators refer to arXiv:1403.6682v3 ([abstract page](https://arxiv.org/abs/1403.6682)): quadratic forms and Pfister forms, pp. 3–4; perfect fields of characteristic two, §6.2, p. 13; Proposition 6.6 and its proof, p. 14.
