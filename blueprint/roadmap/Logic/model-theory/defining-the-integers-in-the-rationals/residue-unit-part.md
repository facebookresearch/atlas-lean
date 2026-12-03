# The residue of the unit part of a rational number

For a natural number $p$ and
$x \in \mathbb{Q}$, write $y = x p^{-v_p(x)} = n / d$ in lowest terms; `residueUnitPart p x` is
$\bar n \cdot \bar d^{-1}$ in $\mathbb{Z}/p\mathbb{Z}$, a total formula (the inverse in
$\mathbb{Z}/p\mathbb{Z}$ is total). For a prime $p$ and $x \neq 0$ it is the residue of the unit
part $y$ of $x$: it is nonzero (`Rat.residueUnitPart_ne_zero`) and equals the
residue `PadicInt.toZMod u` of the unit $u \in \mathbb{Z}_p^\times$ with $x = p^{v_p(x)} u$ in
$\mathbb{Q}_p$ (`Rat.residueUnitPart_eq_toZMod`). For an odd prime $p$, a nonzero residue is a
non-square in $\mathbb{Z}/p\mathbb{Z}$ exactly when its Legendre symbol is $-1$
(`legendreSym.eq_neg_one_iff`), so `¬IsSquare (residueUnitPart p x)` is the condition
$\left(\frac{x p^{-v_p(x)}}{p}\right) = -1$ of the source.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Observation 5, p. 4: "$\left(\frac{b p^{-v_p(b)}}{p}\right) = -1$", and Definition 4, p. 4: "the assoicated residue map by $\varphi_p : \mathbb{Z}_{(p)} \to \mathbb{F}_p$" (sic).
