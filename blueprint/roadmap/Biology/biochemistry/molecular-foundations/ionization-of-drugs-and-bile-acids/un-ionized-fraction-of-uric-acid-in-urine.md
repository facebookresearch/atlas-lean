# Un-ionized fraction of uric acid in urine

Uric acid loses its first proton with $pK_a\approx5.35$ at body temperature, and only the un-ionized acid, which dissolves poorly, tends to come out of urine as crystals. By the Henderson–Hasselbalch equation the un-ionized fraction is $1/(1+10^{\,\mathrm{pH}-5.35})$: one half at pH 5.35, about $69\%$ at pH 5.0, about $18\%$ at pH 6.0 and about $7\%$ at pH 6.5, so raising urine pH from 5.0 to 6.5 cuts it about tenfold.

**Setting.** Uric acid is treated as a weak acid with one ionizable group in the pH range considered, the pair UAH $\rightleftharpoons$ UA⁻ $+\ \mathrm H^+$, at equilibrium with ideal activities, as in the [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md), whose notation ($pK_a$ of the pair, pH of the solution, total concentration $C>0$) is used here. The *un-ionized fraction* $u$ is the concentration of UAH divided by $C$. The numerical items use $pK_a=5.35$, the value at 37 °C given by both sources; items 1 and 2 hold for any $pK_a$.

**Statement.**

1. $u=\dfrac{1}{1+10^{\,\mathrm{pH}-pK_a}}$, and the urate fraction is $1-u=\dfrac{1}{1+10^{\,pK_a-\mathrm{pH}}}$.
2. $u$ is strictly decreasing in pH and equals $1/2$ exactly at $\mathrm{pH}=pK_a$. For two pH values $p_1<p_2$,

    $$
    \frac{u(p_1)}{u(p_2)}=\frac{1+10^{\,p_2-pK_a}}{1+10^{\,p_1-pK_a}}.
    $$

3. With $pK_a=5.35$, to four decimal places: $u=0.6912$ at pH 5.0, $0.5$ at pH 5.35, $0.1829$ at pH 6.0, $0.0661$ at pH 6.5 and $0.0088$ at pH 7.4.
4. With $pK_a=5.35$, $u(5.0)/u(6.5)=(1+10^{1.15})/(1+10^{-0.35})\approx10.5$.

## Context

Kidney stones. Both sources give the $pK_a$ of uric acid as 5.35 at body temperature and say that at urine pH below it most uric acid is in the un-ionized form, which has low solubility and can precipitate and form stones, while at higher urine pH most is ionized and stays in solution. Item 3 puts numbers on that. The page gives only the split between the two forms. It gives no solubility limit, no stone risk and no amount of uric acid in urine, and it does not cover any second dissociation of uric acid or urate salts. The items are computed here from the Henderson–Hasselbalch equation; they are not quoted from the sources. The [uncharged-fraction page](uncharged-fraction-of-a-weak-acid-or-weak-base-drug.md) gives the same formula for drugs, written as a distance from $pK_a$.

## Depends on

- [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Proof depends on

- [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Expansion

*Item 1.* By the Henderson–Hasselbalch equation the deprotonated fraction is $\alpha=1/(1+10^{\,pK_a-\mathrm{pH}})$, which is the urate fraction, and $u=1-\alpha=10^{\,pK_a-\mathrm{pH}}/(1+10^{\,pK_a-\mathrm{pH}})=1/(1+10^{\,\mathrm{pH}-pK_a})$.

*Item 2.* $10^{\,\mathrm{pH}-pK_a}$ is strictly increasing in pH and equals $1$ exactly when $\mathrm{pH}=pK_a$; the ratio is the quotient of the two values of item 1.

*Items 3 and 4.* $10^{-0.35}\approx0.4467$, $10^{0.65}\approx4.4668$, $10^{1.15}\approx14.1254$ and $10^{2.05}\approx112.20$, so $u(5.0)=1/1.4467\approx0.6912$, $u(6.0)=1/5.4668\approx0.1829$, $u(6.5)=1/15.1254\approx0.0661$ and $u(7.4)=1/113.20\approx0.0088$; the ratio is $15.1254/1.4467\approx10.46$.

## Sources

- D. E. Wesson, *High fat intake: a dietary consideration for uric acid nephrolithiasis?*, Kidney International Reports 10(7) (2025) 2091–2093, <https://doi.org/10.1016/j.ekir.2025.05.033>: uric acid pKa is 5.35 at 37 °C; at urine pH below 5.35 most uric acid is in its H⁺-bound, nonionized form (UAH), and un-ionized UAH can precipitate from solution and eventually form a stone; at urine pH above 5.35, certainly above 6.0, most is in the ionized form (UA⁻) and remains in solution.
- Y. Xia, T. Huang, X. Liu and B. Ma, *Association of the uric acid-to-high-density lipoprotein cholesterol ratio with uric acid stones: a single-center retrospective cohort study*, Translational Andrology and Urology 15(8) (2026) 287, <https://doi.org/10.21037/tau-2026-0462>, Discussion: uric acid has a pKa of approximately 5.35 at physiological temperature; when urine pH remains low, a larger fraction is in the non-ionized form, which has markedly reduced solubility and is more prone to precipitation and crystallization.
- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2, "Amino Acids and the Henderson–Hasselbalch Equation: Isoelectric Points", <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>: the Henderson–Hasselbalch equation.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 22, "Nucleotide Metabolism", Section V.C, "Diseases".
