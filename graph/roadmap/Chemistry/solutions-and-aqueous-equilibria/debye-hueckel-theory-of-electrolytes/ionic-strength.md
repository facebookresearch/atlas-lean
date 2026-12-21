# Ionic strength

Ionic strength is half the sum of each ion's molality or amount concentration weighted by the square of its charge number.

Let $i$ index a finite family of solute species, with real amounts $n_i$ and integer charge numbers $z_i$. Write $M$ for the solvent mass and $V$ for the solution volume. In the physical domain, $n_i\ge 0$ in mol, $M>0$ in kg, and $V>0$ in m³ or litres. The [molality](../concentration-units-of-solutions/molality.md) is $m_i=n_i/M$ and the [molarity](../concentration-units-of-solutions/molarity.md) is $c_i=n_i/V$. The ionic strength on the two bases is the pair $(I_m,I_c)$, where

$$
I_m=\frac12\sum_i m_iz_i^2 \quad\text{(molality basis)},\qquad
I_c=\frac12\sum_i c_iz_i^2 \quad\text{(concentration basis)}.
$$

The sums are over all ions: including neutral species with $z_i=0$ does not change the sums. With no ions, both components are zero. The units are mol/kg and mol per chosen volume unit, respectively. The formula is total on real amounts, masses and volumes, with a zero denominator giving zero for the corresponding component.

## Context

Undergraduate physical chemistry. Lewis and Randall introduced the ionic strength empirically; the Debye–Hückel theory explains why dilute-solution activity coefficients depend on composition only through it.

## Remarks

The source's claims beyond the statement above. For pure-solvent density $\rho_A^*$, DeVoe gives the dilute-solution approximations $c_i\approx\rho_A^*m_i$ and $I_c\approx\rho_A^*I_m$ (Section 10.5) (not read; unverified).

## Sources

- E. R. Cohen, T. Cvitaš, J. G. Frey, B. Holmström, K. Kuchitsu, R. Marquardt, I. Mills, F. Pavese, M. Quack, J. Stohner, H. L. Strauss, M. Takami and A. J. Thor, *Quantities, Units and Symbols in Physical Chemistry* (IUPAC Green Book), 3rd edition, RSC Publishing, 2007, Section 2.13, p. 70 (ionic strength, molality basis $I_m=\frac12\sum_im_iz_i^2$ and concentration basis $I_c=\frac12\sum_ic_iz_i^2$, note 2). [doi:10.1039/9781847557889](https://doi.org/10.1039/9781847557889); [IUPAC PDF](https://iupac.org/wp-content/uploads/2019/05/IUPAC-GB3-2012-2ndPrinting-PDFsearchable.pdf)
- H. DeVoe, *Thermodynamics and Chemistry*, 2nd edition, Chemistry LibreTexts edition, Section 10.5, definition of $I_c$ after Eq. 10.5.2 and the relation $I_c=\rho_A^*I_m$ in dilute solution. [Section 10.5](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/10%3A_Electrolyte_Solutions/10.05%3A_Derivation_of_the_Debye-Huckel_Theory)
- IUPAC, *Compendium of Chemical Terminology* (the Gold Book), entry "ionic strength" (I03180): $I_m=\frac12\sum m_Bz_B^2$ over all ions B, and $I_c$ defined analogously. [doi:10.1351/goldbook.I03180](https://doi.org/10.1351/goldbook.I03180)
