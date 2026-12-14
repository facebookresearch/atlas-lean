# Limited integration in an elementary differential tower

Let $(F,\delta)$ be a differential field with constant field $C$. Given $f\in F$ and prescribed nonzero elements $w_1,\dots,w_s\in F^\times$, the **limited-integration problem** asks whether there are $v\in F$ and constants $c_1,\dots,c_s\in C$ such that

$$
f=\delta v+\sum_{j=1}^s c_j\frac{\delta w_j}{w_j}.
$$

## Expansion

The solver for this problem in a purely transcendental elementary tower should be expanded into:

1. its reduction to a parametric Risch differential equation at one primitive or hyperexponential monomial extension, under explicit lower-field solver hypotheses;
2. the parametric logarithmic-derivative problem needed by the hyperexponential cases; and
3. the mutual induction that decides integration, parametric Risch equations, and limited integration together down the tower.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Proof depends on

- [Liouville's structure theorem for elementary antiderivatives](liouville-theorem-elementary-antiderivatives.md)

## Sources

- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 7 (§§7.1–7.3), <https://doi.org/10.1007/b138171>.
