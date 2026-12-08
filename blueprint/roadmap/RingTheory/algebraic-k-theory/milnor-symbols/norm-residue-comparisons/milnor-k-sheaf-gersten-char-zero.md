# Gersten resolution of the Milnor cohomology sheaf in characteristic zero

Let $X$ be smooth of finite type over a field of characteristic zero. The Zariski
cohomology sheaf $\mathcal H^n(\mathbb Z/m(n))$ of the motivic complex has a flasque
Gersten resolution, for $m=0$ (meaning integral coefficients) or $m=2$.
Writing $X^{(r)}$ for the codimension-$r$ points and
$i_x:\operatorname{Spec}\kappa(x)\to X$ for the point morphism, the term in degree
$r$ is

$$
\bigoplus_{x\in X^{(r)}} (i_x)_*\bigl(K_{n-r}^M(\kappa(x))/m\bigr).
$$

Here the quotient by $0$ denotes the integral group. The differential is given
by the Milnor tame residues and residue-field transfers.

## Proof sketch

The homotopy-invariant sheaf with transfers attached to the motivic cohomology
presheaf has the flasque Gersten resolution on the Zariski site. For integral
coefficients the motivic diagonal identifies its field values with Milnor
K-groups; with $\mathbb Z/2$ coefficients the field terms are their mod-two
quotients. Each contraction lowers the Milnor degree by one, giving the
codimension-$r$ summand. For a specialization the map uses the tame residue at
each normalization branch and then the residue-field corestriction to the
field of the specialization, summed over the branches.

## Depends on

- [Milnor K-theory is the integral motivic diagonal](../symbols-and-relations/milnor-symbols-and-steinberg-relations/milnor-k-motivic-diagonal-comparison.md)
- [Discrete-valuation residues in Milnor K-theory](milnor-k-discrete-valuation-residue.md)
- [Transfers in Milnor K-theory](../symbols-and-relations/milnor-symbols-and-steinberg-relations/milnor-k-transfer.md)

## Proof depends on

- [Strict invariance of motivic cohomology sheaves with transfers](../../../../AlgebraicGeometry/motivic-homotopy-theory/motives-and-cohomology/motivic-cohomology-and-comparisons/motivic-cohomology-sheaf-strict-invariance.md)
- [Nisnevich sheaf contraction](../../../../AlgebraicGeometry/motivic-homotopy-theory/orientations-and-slices/orientations-and-cobordism/nisnevich-sheaf-contraction.md)

## Sources

- C. Mazza, V. Voevodsky, and C. Weibel, *Lecture Notes on Motivic Cohomology*, Clay Mathematics Monographs 2, AMS, 2006 — [source edition](https://www.math.rutgers.edu/~weibel/MVWnotes/), Theorem 24.11 and Remark 24.12.
- C. Haesemeyer and C. Weibel, *The Norm Residue Theorem in Motivic Cohomology*, Annals of Mathematics Studies 200, Princeton University Press, 2019 — [source edition](https://press.princeton.edu/books/hardcover/9780691191041/the-norm-residue-theorem-in-motivic-cohomology), §1, printed p. 12 (the Gersten terms and tame boundary maps for the motivic cohomology sheaf).
