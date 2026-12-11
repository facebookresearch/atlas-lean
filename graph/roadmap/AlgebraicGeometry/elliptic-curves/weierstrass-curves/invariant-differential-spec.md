# The invariant differential generates the differentials of the affine Weierstrass curve

Let $F$ be a field and $W$ a Weierstrass curve over $F$ with coefficients
$a_1, a_2, a_3, a_4, a_6$ and discriminant $\Delta_W \ne 0$, and let
$A_W = F[x, y] / (y^2 + a_1 x y + a_3 y - x^3 - a_2 x^2 - a_4 x - a_6)$. Then there is a unique
$\omega_W \in \Omega^1_{A_W/F}$ with $(2y + a_1 x + a_3)\,\omega_W = dx$ and
$(3x^2 + 2a_2 x + a_4 - a_1 y)\,\omega_W = dy$, namely `WeierstrassCurve.invariantDifferential`,
and $\Omega^1_{A_W/F}$ is a free $A_W$-module of rank one with basis $\omega_W$.

Here $A_W$ is `MvPolynomial (Fin 2) F` modulo the Weierstrass polynomial, with $x$ = `X 0` and
$y$ = `X 1`.

## Sources

- P. Deligne, "Preuve des conjectures de Tate et de Shafarevitch [d'après G. Faltings]", Séminaire Bourbaki, exposé 616, Astérisque 121–122 (1985), 25–41, Exemple 1.4, p. 28 (the form $dx/F_y = -dy/F_x$); J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021, Chapter V, §6, p. 211 (the case $y^2 = x^3 + ax + b$ over $\mathbb{C}$). The algebraic statement is proved here.
