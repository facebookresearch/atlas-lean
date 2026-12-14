# Limited integration in an elementary differential tower

Let $F$ be a level of a computable purely transcendental elementary differential tower over a computable constant field $C$ of characteristic $0$. Given $f\in F$ and prescribed nonzero elements $w_1,\dots,w_s\in F^\times$, it is decidable whether there are $v\in F$ and constants $c_1,\dots,c_s\in C$ such that

$$
f=\delta v+\sum_{j=1}^s c_j\frac{\delta w_j}{w_j}.
$$

When such a representation exists, the limited-integration algorithm computes $v$ and the constants $c_j$ by reducing at the top tower generator and recursively solving the resulting parametric equations over the preceding level.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Liouville's structure theorem for elementary antiderivatives](liouville-theorem-elementary-antiderivatives.md)

## Proof depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Liouville's structure theorem for elementary antiderivatives](liouville-theorem-elementary-antiderivatives.md)

## Sources

- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 7 (§7.2), <https://doi.org/10.1007/b138171>.
