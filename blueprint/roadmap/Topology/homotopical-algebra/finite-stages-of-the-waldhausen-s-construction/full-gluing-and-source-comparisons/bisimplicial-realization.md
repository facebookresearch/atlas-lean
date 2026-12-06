# Geometric realization of a bisimplicial set

A bisimplicial set $X$ is a functor $(\Delta\times\Delta)^{\mathrm{op}}\to
\mathrm{Set}$ in a fixed universe. For $p,q\geq 0$, write $X_{p,q}$ for its
value on $([p],[q])$. A fixed first index gives the simplicial set
$X_{p,\bullet}$; the diagonal is the simplicial set with $m$-simplices
$X_{m,m}$ and with both indices acted on by the same simplex map.

The **double geometric realization** $BX$ is the coend

$$BX=\int^{[p],[q]\in\Delta} X_{p,q}\times\Delta^p\times\Delta^q,$$

where the factors $X_{p,q}$ are discrete and $\Delta^p,\Delta^q$ are the
topological standard simplices. Explicitly, it is the quotient of the disjoint
union of these products by
$(X(\alpha,\beta)(x),u,v)\sim (x,\alpha_*u,\beta_*v)$ for
$\alpha:[p']\to[p]$, $\beta:[q']\to[q]$, $x\in X_{p,q}$,
$u\in\Delta^{p'}$, and $v\in\Delta^{q'}$. Here $\alpha_*,\beta_*$ are the
induced affine maps. For a finite number of simplicial indices, **total
realization** uses the same quotient with one simplex factor and one family
of identifications per index. The map on realizations induced by a natural
transformation acts on the $X$-coordinate and leaves the simplex coordinates
unchanged.

## Depends on

- [Simplicial set](../../../simplicial-homotopy-theory/simplicial-set.md)
- [Geometric realization of a simplicial set](../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/geometric-realization.md)

- [Diagonal of a bisimplicial object](../../../not-yet-classified/diagonal/diagonal-functor.md)

## Sources

- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [IV §3, Bisimplicial sets and Definition 3.6, coend and diagonal; IV Remark 8.5.5, multisimplicial realization](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
