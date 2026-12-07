# Number of stereoisomers of an aldose

An open-chain aldose with $k\ge3$ carbons has $k-2$ chirality centres and $2^{k-2}$ stereoisomers: 2 aldotrioses, 4 aldotetroses, 8 aldopentoses and 16 aldohexoses. They come in $2^{k-3}$ pairs of enantiomers, exactly half are D sugars and half are L sugars, and each one has exactly $k-2$ epimers among the others.

**Setting.** An *aldose with $k$ carbons*, $k\ge3$, is the open chain $\mathrm{CHO}-(\mathrm{CHOH})_{k-2}-\mathrm{CH_2OH}$, carbons numbered $1$ (the aldehyde carbon) to $k$. Each of carbons $2,\dots,k-1$ carries four different groups and is a chirality centre with configuration R or S; carbons $1$ and $k$ are not chirality centres. A stereoisomer is recorded by its *configuration vector* $c=(c_2,\dots,c_{k-1})\in\{\mathrm R,\mathrm S\}^{k-2}$, and, as in the first source, different vectors are different stereoisomers: since the two ends of the chain differ, no configuration is its own mirror image. The *enantiomer* of $c$ is the vector $\bar c$ with every entry switched. The sugar is a *D sugar* if $c_{k-1}=\mathrm R$, the configuration of D-glyceraldehyde at the chirality centre farthest from the carbonyl group, and an *L sugar* if $c_{k-1}=\mathrm S$. Two stereoisomers are *epimers* if their vectors differ in exactly one entry.

**Statement.**

1. There are exactly $2^{k-2}$ stereoisomers: $2,4,8,16$ for $k=3,4,5,6$.
2. $c\mapsto\bar c$ pairs every stereoisomer with a different one and is its own inverse, so the stereoisomers form $2^{k-3}$ enantiomer pairs. Each pair has one D sugar and one L sugar, so there are exactly $2^{k-3}$ D sugars: $1,2,4,8$ for $k=3,4,5,6$.
3. Each stereoisomer has exactly $k-2$ epimers, one for each chirality centre. The enantiomer of $c$ is an epimer of $c$ only when $k=3$.

## Context

Carbohydrate chemistry. The counts in items 1 and 2 for $k=4,5,6$ are the ones the first source gives (two D,L pairs of aldotetroses, four of aldopentoses and eight of aldohexoses, named there). Items 1–3 are counted here from the configuration vectors and are not quoted from the sources. The page counts open-chain forms only. Ring closure adds a chirality centre at carbon 1 and gives two anomers of each ring form, which is the subject of the [anomer fractions page](anomer-fractions-of-glucose-from-mutarotation.md). Ketoses, which have one centre fewer, are not counted here.

## Expansion

*Derivation.* Item 1: the configuration vectors are all maps from the $k-2$ centres to $\{\mathrm R,\mathrm S\}$, and there are $2^{k-2}$ of them. Item 2: switching every entry twice gives back $c$, and $\bar c\ne c$ because $k-2\ge1$, so the map splits the $2^{k-2}$ vectors into $2^{k-3}$ pairs. Switching changes $c_{k-1}$, so each pair has one vector with $c_{k-1}=\mathrm R$ and one with $c_{k-1}=\mathrm S$. Item 3: the vectors that differ from $c$ in exactly one entry are obtained by switching one of the $k-2$ entries, which gives $k-2$ different vectors; $\bar c$ differs from $c$ in all $k-2$ entries, which is exactly one only when $k=3$.

## Sources

- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 25.3, "D, L Sugars", <https://openstax.org/books/organic-chemistry/pages/25-3-d-l-sugars> (D sugars have the R configuration of D-glyceraldehyde at the chirality centre farthest from the carbonyl group), and Section 25.4, "Configurations of the Aldoses", <https://openstax.org/books/organic-chemistry/pages/25-4-configurations-of-the-aldoses> (aldotetroses have two chirality centres and $2^2=4$ stereoisomers, aldopentoses three and $2^3=8$, aldohexoses four and $2^4=16$, or eight D,L pairs).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 7, "Introduction to Carbohydrates", Sections II.A, "Isomers and epimers", and II.B, "Enantiomers".
