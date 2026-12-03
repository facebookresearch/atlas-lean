# Bile-salt fraction of a bile acid near its pKa

A bile acid's carboxyl group is half deprotonated (bile salt) exactly at $\mathrm{pH}=pK_a$, and whenever the pH is within $k$ units of $pK_a$ the bile-salt fraction lies between $1/(1+10^{k})$ and $10^{k}/(1+10^{k})$; within one unit, neither form is less than $1/11$ of the total.

**Setting.** A bile acid has one ionizable carboxyl group, $\mathrm{RCOOH}\rightleftharpoons\mathrm H^++\mathrm{RCOO^-}$. Following the source, the protonated molecule is called the *bile acid* and the deprotonated one the *bile salt*. The pair is at equilibrium at a given pH, with ideal activities and constant $pK_a$, as on the [Henderson–Hasselbalch page](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md). Let $s$ be the bile-salt fraction, $[\mathrm{RCOO^-}]$ divided by the total.

**Statement.**

1. $s(\mathrm{pH})=\dfrac{1}{1+10^{\,pK_a-\mathrm{pH}}}$, and $s=1/2$, half bile acid and half bile salt, if and only if $\mathrm{pH}=pK_a$.
2. For every $k\ge0$, if $|\mathrm{pH}-pK_a|\le k$ then
$$\frac{1}{1+10^{k}}\le s\le\frac{10^{k}}{1+10^{k}},$$
with the lower bound reached exactly at $\mathrm{pH}=pK_a-k$ and the upper bound exactly at $\mathrm{pH}=pK_a+k$.
3. In particular, if $|\mathrm{pH}-pK_a|\le1$ then $1/11\le s\le10/11$, so each of the two forms is at least $1/11$ (about 9%) of the total.

## Context

The source gives $pK_a\approx6$ for the carboxyl group and $\mathrm{pH}\approx6$ in the duodenum, and says that about half the molecules there are bile acids and half bile salts. Both numbers are approximate, so the exact half of item 1 holds only in the model at $\mathrm{pH}=pK_a$. Item 3 is what survives the approximation: as long as the duodenal pH and the $pK_a$ differ by at most one unit, $|\mathrm{pH}-pK_a|\le1$, both forms make up between about 9% and 91% of the total. The page says nothing about micelles, solubility or conjugated bile salts.

## Depends on

- [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Proof depends on

- [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Expansion

Item 1 is items 2 and 3 of the [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md) with $\mathrm{HA}=\mathrm{RCOOH}$ and $\mathrm A^-=\mathrm{RCOO^-}$. Item 2: by item 3 of that page $s$ is strictly increasing in pH, so on the interval $pK_a-k\le\mathrm{pH}\le pK_a+k$ it lies between $s(pK_a-k)=1/(1+10^{k})$ and $s(pK_a+k)=1/(1+10^{-k})=10^{k}/(1+10^{k})$, and it takes each end value only at that end. Item 3 is item 2 at $k=1$: $1/(1+10)=1/11$ and $10/(10+1)=10/11$.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 18, "Cholesterol, Lipoprotein, and Steroid Metabolism", Section V.A, "Structure": the carboxyl group of a bile acid has a $pK_a$ of about 6, and in the duodenum (pH about 6) it is protonated in half of the molecules (the bile acids) and deprotonated in the rest (the bile salts).
- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2, "Amino Acids and the Henderson–Hasselbalch Equation: Isoelectric Points", <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>: the Henderson–Hasselbalch equation and equal amounts of the two forms at $\mathrm{pH}=pK_a$.
