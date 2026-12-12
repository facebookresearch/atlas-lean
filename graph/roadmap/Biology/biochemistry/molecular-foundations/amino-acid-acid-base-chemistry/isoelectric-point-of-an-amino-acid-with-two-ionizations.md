# Isoelectric point of an amino acid with two ionizations

For a molecule with exactly two dissociable protons whose three species carry charges $+1$, $0$ and $-1$, as an amino acid with a non-ionizable side chain, the mean charge vanishes at exactly one pH, $pI=(pK_1+pK_2)/2$. At that pH the cation and the anion are present in equal amounts.

**Setting.** In the [proton binding polynomial](proton-binding-polynomial-and-mean-charge.md) model take $N=2$ and $z_0=-1$: the cation $\mathrm H_2\mathrm A^+$, the neutral species HA (for an amino acid the zwitterion) and the anion $\mathrm A^-$, with macroscopic constants $K_1,K_2>0$, $pK_j=-\log_{10}K_j$, and $h=10^{-\mathrm{pH}}$. No ordering of $K_1,K_2$ and no independence of the two groups is assumed.

**Statement.** The mean charge is

$$Z(\mathrm{pH})=\frac{h^2/(K_1K_2)-1}{1+h/K_2+h^2/(K_1K_2)},$$

and $Z(\mathrm{pH})=0$ if and only if

$$\mathrm{pH}=pI=\frac{pK_1+pK_2}{2}.$$

The zero of the mean charge is the pH at which cation and anion balance exactly.

## Context

Undergraduate biochemistry. For alanine, with $pK_1=2.34$ and $pK_2=9.69$ from the [dataset](ionization-constants-of-the-free-standard-amino-acids.md), the formula gives $pI=6.015$ (tabulated $6.01$); the textbook describes alanine at its isoelectric point as primarily zwitterionic. This is the case in which the textbook rule "$pI$ is the mean of the two $pK_a$ values that involve the neutral species" is exact. It needs only the two macroscopic constants; it is not an approximation that separates the two ionizations. For amino acids with an ionizable side chain, textbooks apply the same rule to the two constants flanking the neutral species as a teaching approximation; in the model the [isoelectric point](isoelectric-point.md) is the zero of the mean charge, and for proteins no two-constant rule applies.

## Depends on

- [Proton binding polynomial and mean charge](proton-binding-polynomial-and-mean-charge.md)

## Proof depends on

- [Proton binding polynomial and mean charge](proton-binding-polynomial-and-mean-charge.md)

## Expansion

Here $\beta_1=1/K_2$ and $\beta_2=1/(K_1K_2)$, so $P(h)=1+h/K_2+h^2/(K_1K_2)$, $p_{\mathrm A^-}=1/P$, $p_{\mathrm{HA}}=(h/K_2)/P$ and $p_{\mathrm H_2\mathrm A^+}=(h^2/(K_1K_2))/P$. Then $Z=p_{\mathrm H_2\mathrm A^+}-p_{\mathrm A^-}$ is the displayed quotient, whose denominator is positive; it vanishes exactly when $h^2=K_1K_2$, and taking $-\log_{10}$ gives $\mathrm{pH}=(pK_1+pK_2)/2$.

## Sources

- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2: the isoelectric point as the pH at which an amino acid is exactly balanced between anionic and cationic forms and exists primarily as the zwitterion; for the amino acids with a neutral side chain $pI$ is the average of $pK_{a1}$ and $pK_{a2}$; alanine's value $6.01$, <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>.
- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.1, Table 26.1 (alanine $pK_a$ values $2.34$ and $9.69$), <https://openstax.org/books/organic-chemistry/pages/26-1-structures-of-amino-acids>.
