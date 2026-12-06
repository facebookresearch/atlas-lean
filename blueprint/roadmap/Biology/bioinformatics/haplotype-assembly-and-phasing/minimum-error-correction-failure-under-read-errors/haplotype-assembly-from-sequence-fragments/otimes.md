# Otimes

The site score `x ⊗ y` of two sites, each an observed allele `0` or `1` or uncovered: `0` for
equal observed alleles, `1` for a mismatch, and `1/2` when at least one side is uncovered.
Mazrouee and Wang's ⊗ (Eq. (1)) scores two uncovered sites `0`; that pair never enters `Δ`.

## Remarks

Mazrouee and Wang define, for $x, y \in \{0, 1, -\}$, $x \otimes y = 0$ if $x = y$, $1$ if $x \ne y$ and $x, y \in \{0, 1\}$, and $0.5$ otherwise (Section 2.2, Eq. (1)). Their $\otimes$ thus scores two uncovered sites $0$, where this definition gives $1/2$; such a pair never enters $\Delta$, which sums only over the SNPs covered by either fragment.

## Sources

- S. Mazrouee and W. Wang, "FastHap", Bioinformatics 30(17) (2014), Section 2.2, Eq. (1).
