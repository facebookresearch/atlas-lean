# The two inner-factor conditions for Laurent polynomials

Let $k$ be algebraically closed of characteristic zero. For a nonconstant $h\in k[x,x^{-1}]$, call a decomposition $h=p\circ q$ **nontrivial** if $p,q\in k(x)$ both have degree greater than one. Degree means the maximum of the two polynomial degrees after cancellation.

Both conditions below require $h\notin k(x^m)$ for every integer $m>1$.

- **(H1)** There is no nontrivial decomposition of $h$.
- **(H2)** There is a nontrivial decomposition $h(x)=H(x+\eta x^{-1})$ with $H\in k(t)$ and $\eta\in k^\times$. In **every** nontrivial decomposition $h=p\circ q$, one has $q(x)=\lambda(ax+bx^{-1})$ for some $a,b\in k^\times$ and some $\lambda(t)=(At+B)/(Ct+D)$ over $k$ with $AD-BC\ne0$.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md)
- [Generated subfields](../../../../FieldTheory/extensions-and-closure/generated-subfield.md)
- [Degree of a reduced rational function](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)
- [Linear fractional substitutions](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md)

## Proof depends on

None; these are definitions.

## Sources

- Clemens Fuchs and Umberto Zannier, [*Composite rational functions expressible with few terms*](https://ems.press/content/serial-article-files/31810), *J. Eur. Math. Soc.* **14** (2012), no. 1, 175–208, notation, pp. 176–177, and §3, conditions (H1) and (H2), p. 186.
