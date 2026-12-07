# Anomer fractions of glucose from mutarotation

If an equilibrium solution of a sugar holds only its two anomers, with specific rotations $a\ne b$, and its measured specific rotation is $r$, then the fraction of the $\alpha$ anomer is $(r-b)/(a-b)$. With the values for D-glucopyranose, $+112.2$, $+18.7$ and $+52.6$, this gives about $36\%$ $\alpha$ and $64\%$ $\beta$.

**Setting.** A sugar in water interconverts between two anomers, $\alpha$ and $\beta$, which have the same molar mass, so mass and mole fractions agree. Their specific rotations are $a$ and $b$ with $a\ne b$. A solution in which the two have mass fractions $x$ and $1-x$, $0\le x\le1$, and no other form of the sugar is present, has the specific rotation $r(x)=x\,a+(1-x)\,b$; that is, the optical rotations of the two anomers add. *Mutarotation* is the slow change of the specific rotation of a freshly made solution of either pure anomer to a common final value, the specific rotation of the equilibrium mixture.

**Statement.**

1. $r$ is an affine function of $x$ with $r(1)=a$ and $r(0)=b$, and the fraction is fixed by the rotation: $x=\dfrac{r-b}{a-b}$. The value $r$ lies between $b$ and $a$, and every value in that range comes from exactly one $x$.
2. A solution of pure $\alpha$ starts at $r=a$ and one of pure $\beta$ at $r=b$; if both reach the same equilibrium fraction $x_{\mathrm{eq}}$, both end at the same rotation $r(x_{\mathrm{eq}})$, between $a$ and $b$.
3. For D-glucopyranose with $a=+112.2$, $b=+18.7$ and equilibrium rotation $r=+52.6$, $x_{\mathrm{eq}}=33.9/93.5\approx0.363$, so the equilibrium mixture is about $36\%$ $\alpha$ and $64\%$ $\beta$.

## Context

Carbohydrate chemistry. The source gives the three specific rotations and describes mutarotation as the interconversion of the two anomers through the open chain to an equilibrium mixture, which it states as $37:63$; item 3 computes about $36:64$ from the rotations alone, under the page's assumption that only the two anomers are present. The page does not explain the small difference. Items 1–3 are computed here; they are not quoted from the source. The page does not give the rate of mutarotation or the energy difference between the anomers. Why there are exactly two anomers, one for each configuration of the new chirality centre at carbon 1, ties in with the counting on the [aldose stereoisomers page](number-of-stereoisomers-of-an-aldose.md).

## Expansion

*Derivation.* Item 1: $r(x)=b+(a-b)x$ has slope $a-b\ne0$, so it is a strictly monotone bijection of $[0,1]$ onto the closed interval between $b$ and $a$, and solving for $x$ gives $x=(r-b)/(a-b)$. Item 2: the end value depends only on $x_{\mathrm{eq}}$, and it lies between $a$ and $b$ by item 1. Item 3: $r-b=52.6-18.7=33.9$ and $a-b=112.2-18.7=93.5$, and $33.9/93.5=0.3626\ldots$.

## Sources

- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 25.5, "Cyclic Structures of Monosaccharides: Anomers", <https://openstax.org/books/organic-chemistry/pages/25-5-cyclic-structures-of-monosaccharides-anomers>: a new chirality centre at the former carbonyl carbon gives two anomers on ring closure; specific rotations $+112.2$ for pure $\alpha$-D-glucopyranose and $+18.7$ for pure $\beta$-D-glucopyranose; either solution changes to $+52.6$; mutarotation as the slow interconversion of the anomers by ring opening and reclosure to a $37:63$ equilibrium mixture.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 7, "Introduction to Carbohydrates", Section II.C, "Monosaccharide cyclization", subsection 1, "Anomers".
