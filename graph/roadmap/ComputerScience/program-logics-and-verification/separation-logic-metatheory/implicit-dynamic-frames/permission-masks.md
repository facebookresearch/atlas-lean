# Total heaps, permission masks and restriction

Locations are pairs $(\iota,f)$ of an object identifier and a field identifier, and values are object identifiers, integers and null. A total heap $H$ assigns a value to every location. A mask $\Pi$ assigns each location a rational in $[0,1]$: zero means no permission. Masks $\Pi_1,\Pi_2$ are compatible when $\Pi_1(l)+\Pi_2(l)\le 1$ at every location $l$; their combination $\Pi_1*\Pi_2$ is then the pointwise sum, and it is undefined for masks that are not compatible. Two total heaps agree on a mask, $H\equiv_\Pi H'$, when $H(l)=H'(l)$ at every location with $\Pi(l)>0$.

The restriction $H|_\Pi$ is the partial fractional heap whose domain is exactly the positive support $\{l:\Pi(l)>0\}$ of $\Pi$ and whose entry at a location $l$ of that support is the pair $(H(l),\Pi(l))$. A location with permission zero has no entry, since a partial fractional heap records only non-zero shares. Nothing bounds the support of a mask, and a partial fractional heap is any partial function from locations to such pairs, so $H|_\Pi$ may have infinitely many entries. For a fixed mask, $H\equiv_\Pi H'$ holds if and only if $H|_\Pi=H'|_\Pi$: total heaps that differ only where $\Pi$ is zero have the same restriction.

## Depends on

- [Fractional and counting permission models](../permission-accounting/fractional-and-counting-permission-models.md)
- [Permission algebras and heaps with permissions](../permission-accounting/permission-models.md)

## Proof depends on

Definition only; the equivalence of agreement and equal restrictions is extensionality of partial functions on the positive support.

## Sources

- Matthew J. Parkinson and Alexander J. Summers, [*The Relationship Between Separation Logic and Implicit Dynamic Frames*](https://pm.inf.ethz.ch/publications/ParkinsonSummers11.pdf), ECOOP 2011, Definition 1 (locations and values), Definition 2 (partial fractional heaps: partial functions to pairs of a value and a non-zero permission) and Definitions 6–8 (total heaps, masks, their combination, agreement and restriction), with the remark before Theorem 1 that total heaps with the same restriction differ only at locations the mask gives no permission.
