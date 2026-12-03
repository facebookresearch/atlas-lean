# Uncharged fraction of a weak-acid or weak-base drug

For a drug with one ionizable group, measure the pH from $pK_a$ toward the side where the uncharged form dominates: below $pK_a$ for a weak acid, above it for a weak base. At a distance of $d$ pH units on that side the uncharged fraction is $10^{d}/(1+10^{d})$ for both kinds of drug, so it is at least $10/11$ one unit past $pK_a$ and at least $100/101$ two units past it.

**Setting.** A drug has one ionizable group and is one of two kinds:

- a *weak acid*: the protonated form HA is uncharged, and it can release a proton to form a charged anion $\mathrm A^-$;
- a *weak base*: the protonated form $\mathrm{BH^+}$ is usually charged, and loss of a proton gives the uncharged base B.

The ionizable group is at equilibrium in a solution of the given pH, with ideal activities, as in the [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md), whose notation ($pK_a$ of the pair, pH of the solution, total concentration $C>0$) is used here. For the weak base, the charges of both forms are shifted by the same constant, as that page allows. The *uncharged fraction* $u$ is the concentration of the uncharged form divided by $C$, and the *distance to the uncharged side* is $d=pK_a-\mathrm{pH}$ for a weak acid and $d=\mathrm{pH}-pK_a$ for a weak base, a real number of either sign.

**Statement.**

1. For both kinds of drug, $u=\dfrac{10^{d}}{1+10^{d}}=\dfrac{1}{1+10^{-d}}$.
2. $u$ is strictly increasing in $d$, and $u>1/2$, $u=1/2$ or $u<1/2$ exactly when $d>0$, $d=0$ or $d<0$.
3. For every real $k$, $u\ge 10^{k}/(1+10^{k})$ if and only if $d\ge k$. In particular $u\ge10/11$ (about 91%) exactly when $d\ge1$, and $u\ge100/101$ (about 99%) exactly when $d\ge2$.

## Context

Undergraduate biochemistry and pharmacology. The source says that drugs are best absorbed at the pH where dissociation of their side chains results in the most neutral molecule, and that the effective concentration of the permeable form of each drug at its absorption site is determined by the relative concentrations of the charged and uncharged forms. This page gives only that split. It does not state which form is the permeable one or how fast a drug crosses a membrane, and it is not a model of absorption.

## Depends on

- [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Proof depends on

- [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md)

## Expansion

By the [Henderson–Hasselbalch equation](../amino-acid-acid-base-chemistry/henderson-hasselbalch-equation.md), item 2, with $\alpha$ the deprotonated fraction: for a weak acid the uncharged form is HA, so $u=1-\alpha=1/(1+10^{\,\mathrm{pH}-pK_a})=1/(1+10^{-d})$; for a weak base the pair is $\mathrm{BH^+}\rightleftharpoons\mathrm B$ with the charges shifted by one, as that page allows, the uncharged form is B, so $u=\alpha=1/(1+10^{\,pK_a-\mathrm{pH}})=1/(1+10^{-d})$. Multiplying numerator and denominator by $10^{d}$ gives item 1. Item 2: $10^{-d}$ is strictly decreasing in $d$ and equals $1$ exactly at $d=0$. Item 3 follows from item 2, since $u$ at $d=k$ is $10^{k}/(1+10^{k})$; at $k=1$ and $k=2$ this is $10/11$ and $100/101$.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 1, "Amino Acids and the Role of pH", Section III.D, "pH and drug absorption": "Acid drugs (HA) release a H+, causing a charged anion (A–) to form. Weak bases (BH+) can also release a H+; however, the protonated form of basic drugs is usually charged, and the loss of a proton produces the uncharged base (B)."; "Drugs are best absorbed at the pH where dissociation of their side chains results in the most neutral molecule. The effective concentration of the permeable form of each drug at its absorption site is determined by the relative concentrations of the charged and uncharged forms."
- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2, "Amino Acids and the Henderson–Hasselbalch Equation: Isoelectric Points", <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>: the Henderson–Hasselbalch equation and equal amounts of the two forms at $\mathrm{pH}=pK_a$.
