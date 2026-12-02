# Half ionization of a bile acid at duodenal pH

A bile acid's carboxyl group is half protonated (bile acid) and half deprotonated (bile salt) exactly when the pH equals its $pK_a$; with the textbook values $pK_a\approx6$ and duodenal $\mathrm{pH}\approx6$, about half of the molecules are in each form.

**Setting.** A bile acid has one ionizable carboxyl group, $\mathrm{RCOOH}\rightleftharpoons\mathrm H^++\mathrm{RCOO^-}$. Following the source, the protonated molecule is called the *bile acid* and the deprotonated one the *bile salt*. The pair is at equilibrium at a given pH, with ideal activities and constant $pK_a$, as on the [Henderson–Hasselbalch page](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md). Let $s$ be the bile-salt fraction, $[\mathrm{RCOO^-}]$ divided by the total.

**Statement.**

1. $s(\mathrm{pH})=\dfrac{1}{1+10^{\,pK_a-\mathrm{pH}}}$, and the ratio of bile salt to bile acid is $10^{\,\mathrm{pH}-pK_a}$.
2. $s=1/2$, half bile acid and half bile salt, if and only if $\mathrm{pH}=pK_a$.
3. If $|\mathrm{pH}-pK_a|\le1$, then $1/11\le s\le10/11$: within one pH unit of $pK_a$ neither form is less than about 9% of the total.

## Context

The source gives $pK_a\approx6$ for the carboxyl group and $\mathrm{pH}\approx6$ in the duodenum, so by item 2 about half the molecules there are bile acids and half bile salts. Both numbers are approximate, so the exact half is a statement about the model at $\mathrm{pH}=pK_a$; item 3 shows the split stays between about 9% and 91% if either number is off by up to one unit. The page says nothing about micelles, solubility or conjugated bile salts.

## Depends on

- [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Proof depends on

- [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Expansion

Item 1 is item 2 of the Henderson–Hasselbalch page with $\mathrm{HA}=\mathrm{RCOOH}$ and $\mathrm A^-=\mathrm{RCOO^-}$, and the ratio is its item 1 solved for $[\mathrm A^-]/[\mathrm{HA}]$. Item 2 is its item 3. Item 3: $s$ is increasing in pH, and $s(pK_a-1)=1/(1+10)=1/11$, $s(pK_a+1)=10/(10+1)=10/11$.

The Henderson–Hasselbalch equation is proved in Lean as `Domains.Biology.Biochemistry.HendersonHasselbalch.henderson_hasselbalch`, in the file `Domains/Biology/Biochemistry/HendersonHasselbalch.lean`; items 1 and 2 are that theorem for the bile-acid pair.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 18, "Cholesterol, Lipoprotein, and Steroid Metabolism", Section V.A, "Structure": the carboxyl group of a bile acid has a $pK_a$ of about 6, and in the duodenum (pH about 6) it is protonated in half of the molecules (the bile acids) and deprotonated in the rest (the bile salts).
- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2, "Amino Acids and the Henderson–Hasselbalch Equation: Isoelectric Points", <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>: the Henderson–Hasselbalch equation and equal amounts of the two forms at $\mathrm{pH}=pK_a$.
