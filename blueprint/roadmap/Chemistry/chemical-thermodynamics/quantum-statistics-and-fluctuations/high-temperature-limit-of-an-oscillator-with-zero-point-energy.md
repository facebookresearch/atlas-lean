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

## Depends on

None.

## Proof depends on

None.

## Expansion

For an oscillator with levels $(n+\tfrac12)h\nu$ in the canonical ensemble, the geometric-series partition function gives the mean energy $\varepsilon_{1/2}$ (Ellgen, Section 22.6, per oscillator); $\varepsilon_0$ is Planck's oscillator energy, the same with the zero-point term removed. Items 1–3 are calculus consequences of these mean-energy formulas. Item 1: with $y=x/2$, $\varepsilon_0=kT\cdot x/(e^x-1)$ and $\varepsilon_{1/2}=kT\cdot y\coth y$, and $x/(e^x-1)<1<y\coth y$ for $x,y>0$ because $e^x>1+x$ and $\tanh y<y$. Item 2: the generating function $x/(e^x-1)=\sum_{n\ge0}B_nx^n/n!$ for $|x|<2\pi$, with $B_0=1$, $B_1=-\tfrac12$, $B_2=\tfrac16$, $B_4=-\tfrac1{30}$ and $B_3=B_5=0$ (DLMF, eq. 24.2.1 and Table 24.2.1), gives $x/(e^x-1)=1-x/2+x^2/12-x^4/720+O(x^6)$ as $x\to0$. Multiplying by $kT$ and using $kT\,x^n=(h\nu)^n(kT)^{1-n}$ gives the expansion of $\varepsilon_0$; there is no $x^3$ term, so the remainder is $O(T^{-3})$. Adding $h\nu/2=kTx/2$ cancels the constant term. Item 3 follows from item 2.

The calculation assumes a fixed frequency. It does not by itself give the rotational heat capacity of a molecule; that would require a model of the rotational energy levels.

## Sources

- A. Einstein and O. Stern, Einige Argumente für die Annahme einer molekularen Agitation beim absoluten Nullpunkt, *Annalen der Physik* 345 (1913) 551–560, [doi:10.1002/andp.19133450309](https://doi.org/10.1002/andp.19133450309).
- P. Ellgen, *Thermodynamics and Chemical Equilibrium*, LibreTexts, [Section 22.6](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/Thermodynamics_and_Chemical_Equilibrium_%28Ellgen%29/22%3A_Some_Basic_Applications_of_Statistical_Thermodynamics/22.06%3A_Energy_and_Heat_Capacity_of_the_Einstein_Crystal), the partition function and mean energy of a harmonic oscillator with zero-point energy.
- NIST Digital Library of Mathematical Functions, [Section 24.2](https://dlmf.nist.gov/24.2), eq. 24.2.1 and Table 24.2.1: the generating function of the Bernoulli numbers and their values.
- P. W. Milonni and M.-L. Shih, Zero-point energy in early quantum theory, *American Journal of Physics* 59 (1991) 684–698, [doi:10.1119/1.16772](https://doi.org/10.1119/1.16772).
