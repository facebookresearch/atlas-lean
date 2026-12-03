# Bicarbonate buffer of blood

In blood the pair of dissolved carbon dioxide and bicarbonate sets the pH through the ratio of the two: $\mathrm{pH}=6.1+\log_{10}\big([\mathrm{HCO_3^-}]/(0.03\,P_{\mathrm{CO_2}})\big)$, with the bicarbonate concentration in mmol/L and the carbon dioxide partial pressure in mmHg. At a bicarbonate concentration of 24 mmol/L and a partial pressure of 40 mmHg the ratio of bicarbonate to dissolved carbon dioxide is 20 to 1 and the pH is 7.40.

**Setting.** Blood plasma at body temperature. Carbon dioxide, water, carbonic acid, hydrogen ion and bicarbonate are related by $\mathrm{CO_2}+\mathrm{H_2O}\rightleftharpoons\mathrm{H_2CO_3}\rightleftharpoons\mathrm H^++\mathrm{HCO_3^-}$, the first step catalysed by carbonic anhydrase. Dissolved carbon dioxide has concentration $[\mathrm{CO_2}]=s\,P_{\mathrm{CO_2}}$ as in [Henry's law](../../../Chemistry/solutions-and-aqueous-equilibria/henry-s-law/README.md), with the solubility coefficient $s=0.03$ mmol/L per mmHg of the cited sources. The acid of the pair is represented by $0.03\,P_{\mathrm{CO_2}}$, with the apparent $pK_a$ value $6.1$ of the sources; the page does not separate dissolved carbon dioxide from carbonic acid. Both constants are taken as given; they refer to body temperature and blood, and the page does not derive them. Concentrations are in mmol/L and $P_{\mathrm{CO_2}}$ is in mmHg.

**Statement.** If $[\mathrm{HCO_3^-}]>0$ and $P_{\mathrm{CO_2}}>0$, then

$$
\mathrm{pH}=6.1+\log_{10}\frac{[\mathrm{HCO_3^-}]}{0.03\,P_{\mathrm{CO_2}}}.
$$

1. The pH depends on the two quantities only through the ratio $[\mathrm{HCO_3^-}]/P_{\mathrm{CO_2}}$. Doubling $P_{\mathrm{CO_2}}$ at fixed $[\mathrm{HCO_3^-}]$ lowers the pH by $\log_{10}2\approx0.30$, and doubling $[\mathrm{HCO_3^-}]$ at fixed $P_{\mathrm{CO_2}}$ raises it by the same amount.
2. $\mathrm{pH}=6.1$ if and only if $[\mathrm{HCO_3^-}]=0.03\,P_{\mathrm{CO_2}}$, that is, bicarbonate and dissolved carbon dioxide are equal.
3. For $[\mathrm{HCO_3^-}]=24$ mmol/L and $P_{\mathrm{CO_2}}=40$ mmHg, $[\mathrm{CO_2}]=1.2$ mmol/L, the ratio of bicarbonate to dissolved carbon dioxide is $20$, and $\mathrm{pH}=6.1+\log_{10}20\approx7.40$.

## Context

Undergraduate biochemistry and physiology. The page is the [Henderson–Hasselbalch equation](../../biochemistry/molecular-foundations/amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md) for the acid–base pair that buffers blood, with the dissolved carbon dioxide written through its partial pressure. The textbook source states that bicarbonate and carbonic acid are present in blood in a 20 to 1 ratio when the pH is in the normal range; item 3 shows that the equation gives that ratio at $\mathrm{pH}=7.40$. The page says nothing about how the body regulates the two quantities (lungs for carbon dioxide, kidneys for bicarbonate), about other buffers such as proteins and phosphate, or about the clinical interpretation of a blood-gas result. Items 1–3 are computed here from the equation; they are not quoted from the sources.

## Depends on

- [Henderson–Hasselbalch equation](../../biochemistry/molecular-foundations/amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Proof depends on

- [Henderson–Hasselbalch equation](../../biochemistry/molecular-foundations/amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Expansion

The Statement is item 1 of the Henderson–Hasselbalch page for $\mathrm{HA}=$ dissolved carbon dioxide and $\mathrm A^-=\mathrm{HCO_3^-}$, with $pK_a=6.1$ and $[\mathrm{HA}]=0.03\,P_{\mathrm{CO_2}}$. Item 1: $\log_{10}(2x)=\log_{10}2+\log_{10}x$, and halving the denominator or doubling the numerator adds $\log_{10}2$ while the opposite change subtracts it. Item 2: the logarithm is zero exactly when its argument is $1$. Item 3: $0.03\cdot40=1.2$, $24/1.2=20$ and $\log_{10}20=1.301$.

*Worked value from the cited guide.* For $[\mathrm{HCO_3^-}]=7$ mmol/L and $P_{\mathrm{CO_2}}=22$ mmHg, $0.03\cdot22=0.66$, $7/0.66\approx10.6$ and $\mathrm{pH}=6.1+\log_{10}10.6\approx7.13$. The guide prints $7.125$ for this calculation and reports a measured pH of $7.12$ for the same sample, which it calls consistent.

## Sources

- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, Rice University (2022), Section 26.4 "Acid-Base Balance", <https://openstax.org/books/anatomy-and-physiology-2e/pages/26-4-acid-base-balance>, "Buffer Systems in the Body": the bicarbonate buffer, in which carbonic acid and bicarbonate are present in the blood in a 20 to 1 ratio when the pH is in the normal range, carbonic acid levels are controlled by the exhalation of carbon dioxide, and carbonic anhydrase acts in red blood cells.
- T. Habib, A. Nair, S. Murphy, H. Saeed and N. Ishaya, "Mastering blood gas interpretation: a practical guide for primary care providers", *South African Family Practice* 67(1) (2025), a6058, <https://doi.org/10.4102/safp.v67i1.6058> (CC BY): Equation 1, $\mathrm{pH}=6.1+\log(\mathrm{HCO_3^-}/0.03\times\mathrm{PaCO_2})$, with $6.1$ the $pK_a$ of carbonic acid at body temperature and $0.03$ the solubility coefficient of carbon dioxide in blood in mmol/L per mmHg; the worked example with $\mathrm{HCO_3^-}=7$ mmol/L, $\mathrm{PaCO_2}=22$ mmHg and a reported pH of $7.12$, giving $7.125$.
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 4.2.1.1, carbonic anhydrase, $\mathrm{H_2CO_3}=\mathrm{CO_2}+\mathrm{H_2O}$, with the comment that the enzyme catalyses the reversible hydration of $\mathrm{CO_2}$ to carbonic acid, which dissociates to hydrogencarbonate above neutral pH (created 1961, modified 2016).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 1, "Amino Acids and the Role of pH", Section III.C, "Buffering the blood, the bicarbonate buffer system".
