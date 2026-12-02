# Uncharged fraction of a weak-acid or weak-base drug

For a drug with one ionizable group of acid dissociation constant $pK_a$, the uncharged fraction at a given pH is $1/(1+10^{\,\mathrm{pH}-pK_a})$ if the drug is a weak acid and $1/(1+10^{\,pK_a-\mathrm{pH}})$ if it is a weak base; the first falls and the second rises as the pH goes up.

**Setting.** A drug has one ionizable group and one of two kinds of acid–base pair:

- a *weak acid*, $\mathrm{HA}\rightleftharpoons\mathrm H^++\mathrm A^-$, whose protonated form HA is uncharged and whose deprotonated form $\mathrm A^-$ is charged;
- a *weak base*, $\mathrm{BH^+}\rightleftharpoons\mathrm B+\mathrm H^+$, whose protonated form $\mathrm{BH^+}$ is charged and whose deprotonated form B is uncharged.

In both cases the pair is at equilibrium in a solution of the given pH, with ideal activities, as in the [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md), whose notation ($pK_a$ of the pair, pH of the solution, total concentration $C>0$) is used here. The *uncharged fraction* $u$ is the concentration of the uncharged form divided by $C$.

**Statement.**

1. For a weak acid, $u_{\mathrm{acid}}(\mathrm{pH})=[\mathrm{HA}]/C=\dfrac{1}{1+10^{\,\mathrm{pH}-pK_a}}$.
2. For a weak base, $u_{\mathrm{base}}(\mathrm{pH})=[\mathrm B]/C=\dfrac{1}{1+10^{\,pK_a-\mathrm{pH}}}$.
3. $u_{\mathrm{acid}}$ is strictly decreasing and $u_{\mathrm{base}}$ strictly increasing in pH. Both equal $1/2$ exactly at $\mathrm{pH}=pK_a$. The uncharged form is the larger part, $u>1/2$, exactly when $\mathrm{pH}<pK_a$ for a weak acid and exactly when $\mathrm{pH}>pK_a$ for a weak base.
4. Moving the pH by $d$ units away from $pK_a$ toward the uncharged side gives $u=10^{d}/(1+10^{d})$; so $u=10/11\approx0.91$ at $d=1$ and $u=100/101\approx0.99$ at $d=2$.

## Context

Undergraduate biochemistry and pharmacology. The source says that drugs are best absorbed at the pH where dissociation gives the most neutral molecule, and that the effective concentration of the permeable form at the absorption site is set by the relative amounts of the charged and uncharged forms. This page gives only that split. It does not state which form crosses a membrane or how fast, and it is not a model of absorption.

## Depends on

- [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Proof depends on

- [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Expansion

Item 1 is $1-\alpha$ of the Henderson–Hasselbalch page, item 2 of that page, with $\alpha$ the deprotonated fraction. Item 2 is $\alpha$ itself, read for the pair $\mathrm{BH^+}\rightleftharpoons\mathrm B+\mathrm H^+$ (the page allows the charges of both forms to be shifted by the same constant). Item 3 follows from item 3 of that page. Item 4: for a weak acid put $\mathrm{pH}=pK_a-d$ in item 1, and for a weak base put $\mathrm{pH}=pK_a+d$ in item 2.

The Henderson–Hasselbalch equation is proved in Lean as `Domains.Biology.Biochemistry.HendersonHasselbalch.henderson_hasselbalch`, in the file `Domains/Biology/Biochemistry/HendersonHasselbalch.lean`. Items 1–3 here are that theorem applied to the two pairs above, with the uncharged form named.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 1, "Amino Acids and the Role of pH", Section III.D, "pH and drug absorption": acid drugs HA release a proton to form a charged anion $\mathrm A^-$; the protonated form of a weak base $\mathrm{BH^+}$ is usually charged and loss of a proton gives the uncharged base B; the pairs $\mathrm{HA}\rightleftharpoons\mathrm H^++\mathrm A^-$ and $\mathrm{BH^+}\rightleftharpoons\mathrm B+\mathrm H^+$; drugs are best absorbed at the pH where dissociation gives the most neutral molecule.
- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2, "Amino Acids and the Henderson–Hasselbalch Equation: Isoelectric Points", <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>: the Henderson–Hasselbalch equation and equal amounts of the two forms at $\mathrm{pH}=pK_a$.
