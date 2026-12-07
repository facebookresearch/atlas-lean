# Body mass index in metric and US units

Body mass index is body mass divided by the square of height, $\mathrm{BMI}=m/h^2$ in kg/m². In pounds and inches the same number is $c\,W/H^2$ with $c=0.4535924/0.0254^2\approx703.07$, so the common factor $703$ reads about $0.01\%$ low. At a fixed height $h$, the mass at a given BMI $B$ is $Bh^2$.

**Setting.** A person has mass $m>0$ in kilograms and height $h>0$ in meters, or equivalently weight $W>0$ in pounds (avoirdupois) and height $H>0$ in inches, with $m=0.4535924\,W$ and $h=0.0254\,H$, the conversion factors listed by NIST. The *body mass index* is

$$
\mathrm{BMI}=\frac{m}{h^2}\quad(\mathrm{kg/m^2}).
$$

**Statement.**

1. $\mathrm{BMI}=c\,\dfrac{W}{H^2}$ with $c=\dfrac{0.4535924}{0.0254^2}=703.0696\ldots$
2. Writing $\mathrm{BMI}_{703}=703\,W/H^2$, $\mathrm{BMI}_{703}/\mathrm{BMI}=703/c=1-\varepsilon$ with $\varepsilon\approx9.9\times10^{-5}$, so $\mathrm{BMI}-\mathrm{BMI}_{703}<0.01$ whenever $\mathrm{BMI}<100$.
3. At fixed height, $\mathrm{BMI}$ is proportional to mass, and the mass at which $\mathrm{BMI}=B$ is $Bh^2$. For $h=1.75$ m, $\mathrm{BMI}=25$ at $76.5625$ kg and $\mathrm{BMI}=30$ at $91.875$ kg.
4. If mass and the square of height scale by the same factor, BMI does not change.

The page states a definition and unit arithmetic. It makes no claim about body fat, health risk or the cut-off values.

## Context

Obesity. The first source writes the US formula as weight in pounds divided by height in inches squared, times 703, uses the cut-offs 25 to 30 kg/m² for overweight and above 30 kg/m² for obesity, and argues that BMI is an imprecise estimate that does not measure body fat. Item 3 gives the masses that correspond to those two cut-offs at one height. Items 1–4 are computed here from the definition and the conversion factors; they are not quoted from the sources.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Item 1.* $m/h^2=0.4535924\,W/(0.0254\,H)^2=(0.4535924/0.00064516)\,W/H^2$, and $0.4535924/0.00064516=703.0696\ldots$

*Item 2.* $703/703.0696\ldots=0.999901\ldots$, so $\varepsilon\approx9.9\times10^{-5}$ and $\mathrm{BMI}-\mathrm{BMI}_{703}=\varepsilon\,\mathrm{BMI}<9.9\times10^{-5}\cdot100<0.01$.

*Items 3 and 4.* $m=Bh^2$ solves $m/h^2=B$; $1.75^2=3.0625$, and $25\cdot3.0625=76.5625$, $30\cdot3.0625=91.875$. Replacing $m$ by $km$ and $h^2$ by $kh^2$ leaves $m/h^2$ unchanged.

## Sources

- N. R. Shah and E. R. Braverman, *Measuring adiposity in patients: the utility of body mass index (BMI), percent body fat, and leptin*, PLoS ONE 7(4) (2012) e33308, <https://doi.org/10.1371/journal.pone.0033308>, Introduction: the BMI formula, weight in pounds divided by height in inches squared, times 703; overweight defined as BMI between 25 and 30 kg/m² and obesity as BMI above 30 kg/m²; BMI is not a measurement of adiposity but an imprecise estimate.
- National Institute of Standards and Technology, *NIST Guide to the SI*, Special Publication 811, Appendix B.8, "Factors for units listed alphabetically", <https://www.nist.gov/pml/special-publication-811/nist-guide-si-appendix-b-conversion-factors/nist-guide-si-appendix-b8>: inch to meter, 2.54 × 10⁻²; pound (avoirdupois) to kilogram, 4.535 924 × 10⁻¹.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 26, "Obesity", Section II.A, "Body mass index".
