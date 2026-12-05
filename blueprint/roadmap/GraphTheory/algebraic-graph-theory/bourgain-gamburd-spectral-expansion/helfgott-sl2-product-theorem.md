# Helfgott's product theorem in $\mathrm{SL}_2(\mathbb{F}_p)$

Every generating subset $A \subseteq \mathrm{SL}_2(\mathbb{F}_p)$ of size below $|\mathrm{SL}_2(\mathbb{F}_p)|^{1 - \delta}$ grows polynomially under triple multiplication: $|A \cdot A \cdot A| \ge c_\delta |A|^{1 + \varepsilon(\delta)}$.

For every real $\delta \in (0, 1)$ there exist constants $\varepsilon = \varepsilon(\delta) > 0$ and $c = c(\delta) > 0$ such that for every prime $p$ and every subset $A \subseteq \mathrm{SL}_2(\mathbb{F}_p)$ that generates $\mathrm{SL}_2(\mathbb{F}_p)$ and satisfies

$$|A| < |\mathrm{SL}_2(\mathbb{F}_p)|^{1 - \delta},$$

the threefold product set $A \cdot A \cdot A = \{a_1 a_2 a_3 : a_i \in A\}$ obeys

$$|A \cdot A \cdot A| \ge c |A|^{1 + \varepsilon}.$$

Helfgott's proof reduces growth in the non-abelian group $\mathrm{SL}_2(\mathbb{F}_p)$ to the prime-field sum-product theorem by studying the set of traces $\mathrm{tr}(A)$ and intersections of $A \cdot A^{-1}$ with maximal tori and Borel subgroups (escape from proper algebraic subvarieties). For large sets $|A| > |\mathrm{SL}_2(\mathbb{F}_p)| ((p-1)/2)^{-1/3}$ (with $p$ an odd prime), Frobenius quasirandomness instead forces $A \cdot A \cdot A = \mathrm{SL}_2(\mathbb{F}_p)$ directly.

## Depends on

None.

## Proof depends on

- [Bourgain–Katz–Tao sum-product theorem over prime fields](../../../Combinatorics/additive-combinatorics/sumsets-inverse-theorems/bourgain-sum-product-and-subgroup-sums/bourgain-katz-tao-prime-field-sum-product.md)
- [Bourgain–Glibichuk–Konyagin sum-product theorem for small subsets of $\mathbb{F}_p$](../../../Combinatorics/additive-combinatorics/sumsets-inverse-theorems/bourgain-sum-product-and-subgroup-sums/bourgain-glibichuk-konyagin-sum-product-small-sets.md)
- [Additive energy to small-doubling bridge in abelian groups](../../../Combinatorics/additive-combinatorics/sumsets-inverse-theorems/bourgain-sum-product-and-subgroup-sums/additive-multiplicative-energy-bsg-bridge.md)

## Remarks

The complementary large-set growth regime $|A| \asymp p^{5/2}$ proved via quasirandomness is recorded at [Sets of size about $p^{5/2}$ in $\mathrm{SL}_2(\mathbb{F}_p)$ grow under multiplication](../../../GroupTheory/combinatorics-in-groups/product-growth-in-special-linear-groups-over-fin/conjecture-holds.md).

## Sources

- H. A. Helfgott, *Growth and generation in $\mathrm{SL}_2(\mathbb{Z}/p\mathbb{Z})$*, Ann. of Math. 167(2) (2008), 601–623, Main Theorem, [DOI: 10.4007/annals.2008.167.601](https://doi.org/10.4007/annals.2008.167.601).
