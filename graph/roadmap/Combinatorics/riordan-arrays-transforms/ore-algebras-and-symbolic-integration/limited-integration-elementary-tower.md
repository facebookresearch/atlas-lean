# Limited integration in an elementary differential tower

Let $K$ be a computable field of characteristic $0$ with effective arithmetic, polynomial factorization, and linear-independence testing over $\mathbb Q$ in $\overline K$. Let $F$ be a level of a purely transcendental elementary differential tower over $K(x)$ with constant field $C_F=K$. Given $f\in F$ and prescribed nonzero elements $w_1,\dots,w_s\in F^\times$, it is decidable whether there are $v\in F$ and constants $c_1,\dots,c_s\in K$ such that

$$
f=\delta v+\sum_{j=1}^s c_j\frac{\delta w_j}{w_j}.
$$

When such a representation exists, the limited-integration algorithm computes $v$ and the constants $c_j$.

## Expansion

The solver for this problem in a purely transcendental elementary tower should be expanded into:

1. its reduction to a parametric Risch differential equation at one primitive or hyperexponential monomial extension, under explicit lower-field solver hypotheses;
2. the parametric logarithmic-derivative problem needed by the hyperexponential cases; and
3. the mutual induction that decides integration, parametric Risch equations, and limited integration together down the tower.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Proof depends on

None.

## Sources

- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 7 (§§7.1–7.3), <https://doi.org/10.1007/b138171>.
