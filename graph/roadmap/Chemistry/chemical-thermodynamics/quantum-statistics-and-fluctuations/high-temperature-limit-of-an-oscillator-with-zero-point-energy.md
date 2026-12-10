# High-temperature limit of an oscillator with zero-point energy

At high temperature Planck's oscillator energy $h\nu/(e^{h\nu/kT}-1)$ falls short of the classical value $kT$ by $h\nu/2$; adding the zero-point energy $h\nu/2$ removes the offset, so the mean energy exceeds $kT$ by only $(h\nu)^2/(12kT)+O(T^{-3})$.

Let $h,\nu,k>0$, $T>0$ and $x=h\nu/(kT)$. Define

$$\varepsilon_0(T)=\frac{h\nu}{e^{x}-1},\qquad \varepsilon_{1/2}(T)=\varepsilon_0(T)+\frac{h\nu}2=\frac{h\nu}2\coth\frac x2 .$$

Then:

1. $\varepsilon_0(T)<kT<\varepsilon_{1/2}(T)$ for every $T>0$;
2. as $T\to\infty$,

    $$\varepsilon_0(T)=kT-\frac{h\nu}2+\frac{(h\nu)^2}{12kT}+O(T^{-3}),\qquad \varepsilon_{1/2}(T)=kT+\frac{(h\nu)^2}{12kT}+O(T^{-3});$$

3. hence $\varepsilon_{1/2}(T)-kT\to0$ while $\varepsilon_0(T)-kT\to-h\nu/2$.

Both functions have the same derivative in $T$, so for an oscillator of fixed frequency the zero-point energy is invisible in the heat capacity.

## Sources

- A. Einstein and O. Stern, Einige Argumente für die Annahme einer molekularen Agitation beim absoluten Nullpunkt, *Annalen der Physik* 345 (1913) 551–560, [doi:10.1002/andp.19133450309](https://doi.org/10.1002/andp.19133450309).
- P. Ellgen, *Thermodynamics and Chemical Equilibrium*, LibreTexts, [Section 22.6](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/Thermodynamics_and_Chemical_Equilibrium_%28Ellgen%29/22%3A_Some_Basic_Applications_of_Statistical_Thermodynamics/22.06%3A_Energy_and_Heat_Capacity_of_the_Einstein_Crystal), the partition function and mean energy of a harmonic oscillator with zero-point energy.
- NIST Digital Library of Mathematical Functions, [Section 24.2](https://dlmf.nist.gov/24.2), eq. 24.2.1 and Table 24.2.1: the generating function of the Bernoulli numbers and their values.
- P. W. Milonni and M.-L. Shih, Zero-point energy in early quantum theory, *American Journal of Physics* 59 (1991) 684–698, [doi:10.1119/1.16772](https://doi.org/10.1119/1.16772).
