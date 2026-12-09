# Fixed-point ring encoding: recovery needs the range condition

For $k = 4$ and
$q = 17 > 2^4$: $7 \in \mathbb{Z}_{\langle 4\rangle}$ but
$7 \cdot 7 = 49 \notin \mathbb{Z}_{\langle 4\rangle}$, and
$\mathrm{fld}(7)\,\mathrm{fld}(7) = 15 = \mathrm{fld}(-2)$ in `ZMod 17` with
$-2 \in \mathbb{Z}_{\langle 4\rangle}$. So $-2$, not $49$, is the only element of
$\mathbb{Z}_{\langle 4\rangle}$ that `fld 17` sends to $\mathrm{fld}(7)\,\mathrm{fld}(7)$, and it
is the signed residue `ZMod.valMinAbs` of $\mathrm{fld}(7)\,\mathrm{fld}(7)$.

## Sources

- Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, for $\mathbb{Z}_{\langle k\rangle}$, $\mathrm{fld}$ and the identity printed without the range condition; the instance is not in the source.
