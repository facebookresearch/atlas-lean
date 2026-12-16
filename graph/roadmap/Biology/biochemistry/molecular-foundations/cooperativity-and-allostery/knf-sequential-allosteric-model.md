# Koshland–Némethy–Filmer sequential allosteric model

In the Koshland–Némethy–Filmer (KNF) sequential induced-fit model, each subunit changes conformation from $A$ to $B$ only upon binding ligand, and cooperativity arises directly from subunit–subunit interface interaction factors $K_{AB}$ and $K_{BB}$ rather than a concerted global transition.

**Definition.** Consider a symmetric dimer ($n = 2$ identical ligand-binding subunits) in which each unliganded subunit is in state $A$ and each liganded subunit switches to state $B$. Fix positive equilibrium parameters: intrinsic ligand association constant $K_s > 0$ (units $\mathrm{M}^{-1}$), conformational transition constant $K_t = [B]/[A] > 0$, and dimensionless pairwise interface interaction factors $K_{AB} > 0$ (relative to $K_{AA} = 1$) and $K_{BB} > 0$.

For free ligand concentration $x \ge 0$, the **KNF dimer binding polynomial** (normalized to the unliganded $AA$ species) is

$$P_{\mathrm{KNF}}(x) = 1 + 2 K_s K_t K_{AB}\, x + K_s^2 K_t^2 K_{BB}\, x^2,$$

which is an Adair binding polynomial of degree $2$ with overall association constants $\beta_1 = 2 K_s K_t K_{AB}$ and $\beta_2 = K_s^2 K_t^2 K_{BB}$, and fractional saturation

$$Y_{\mathrm{KNF}}(x) = \frac{K_s K_t K_{AB}\, x + K_s^2 K_t^2 K_{BB}\, x^2}{1 + 2 K_s K_t K_{AB}\, x + K_s^2 K_t^2 K_{BB}\, x^2}.$$

For general oligomers ($n \ge 3$), the KNF binding polynomial depends on the contact graph of subunits (such as tetrahedral, square, or linear geometries) through the counts of $AB$ and $BB$ contacts in each ligation state.

## Depends on

- [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md)

## Proof depends on

None.

## Sources

- D. E. Koshland, G. Némethy, and D. Filmer, "Comparison of Experimental Binding Data and Theoretical Models in Proteins Containing Subunits", *Biochemistry* 5(1) (1966), 365–385, Sec. "Sequential Model", Table I. <https://doi.org/10.1021/bi00865a047>
