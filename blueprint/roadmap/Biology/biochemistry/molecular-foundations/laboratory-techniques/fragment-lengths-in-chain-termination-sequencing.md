# Fragment lengths in chain-termination sequencing

In chain-termination (dideoxy) sequencing, a polymerase copying the template stops for good when it adds a dideoxynucleotide, which lacks the 3′ hydroxyl needed to add the next nucleotide. If at each template position that calls for base X the polymerase adds the dideoxy form of X with the same probability $p$, independently, then the copy ends at the $j$-th such position with probability $(1-p)^{j-1}p$, a geometric law with mean $1/p$; when the two forms compete with a fixed preference $r$, $p=r\,d/(r\,d+n)$ for dideoxy and deoxy concentrations $d$ and $n$.

**Setting.** A primer is extended along a single-stranded template. Number $1,2,3,\dots$ the template positions, in the order the polymerase reaches them, at which the template calls for a fixed base X, and assume there are at least $j$ such positions for every $j$ considered. At each of these positions the polymerase adds either the dideoxy form ddX, which ends the copy, or the normal deoxy form dX, which lets it continue. The model assumes that this choice is made with the same probability $p\in(0,1)$ of ddX at every X position, independently of the earlier choices, and that copies end only this way. $J$ is the number of the X position at which the copy ends. For item 4, ddXTP and dXTP are present at concentrations $d>0$ and $n>0$, and the polymerase adds ddX with probability $p=r\,d/(r\,d+n)$, where $r>0$ is a fixed preference for the dideoxy form relative to the deoxy form.

**Statement.**

1. $\Pr(J=j)=(1-p)^{j-1}p$ for $j=1,2,\dots$, and these probabilities sum to $1$.
2. $\Pr(J>j)=(1-p)^{j}$, so the share of copies that reach beyond the $j$-th X position falls geometrically with $j$, and it is at least $q\in(0,1)$ exactly when $p\le1-q^{1/j}$.
3. $\mathbb E[J]=1/p$.
4. With $p=r\,d/(r\,d+n)$, $\mathbb E[J]=1+\dfrac{n}{r\,d}$, which is strictly increasing in the ratio $n/d$: more deoxy relative to dideoxy gives longer copies on average.

The page states an idealized probability model. It gives no values of $r$ for any polymerase and makes no claim about how fragments are separated or read.

## Context

DNA sequencing. The first source introduced the method, using dideoxynucleoside triphosphates as specific chain-terminating inhibitors of DNA polymerase; the second explains that the dideoxynucleotides lack the hydroxyl group at the site where the next nucleotide attaches, so each one incorporated ends replication and the reaction gives many copies that end at different points. Items 1–4 are computed here from the stated model; they are not quoted from the sources. The ends at different X positions are what the [gel electrophoresis page](separation-by-gel-electrophoresis.md) separates by size.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Item 1.* The copy ends at the $j$-th X position exactly when dX is chosen at the first $j-1$ and ddX at the $j$-th; by independence this has probability $(1-p)^{j-1}p$. The geometric series gives $\sum_{j\ge1}(1-p)^{j-1}p=p/(1-(1-p))=1$.

*Item 2.* $J>j$ exactly when dX is chosen at the first $j$ X positions, probability $(1-p)^j$. Since $0<1-p<1$ this falls strictly with $j$. Also $(1-p)^j\ge q$ exactly when $1-p\ge q^{1/j}$, because $x\mapsto x^{j}$ is strictly increasing on $[0,1]$.

*Item 3.* $\mathbb E[J]=\sum_{j\ge0}\Pr(J>j)=\sum_{j\ge0}(1-p)^j=1/p$.

*Item 4.* $1/p=(r\,d+n)/(r\,d)=1+n/(r\,d)$, which is affine in $n/d$ with slope $1/r>0$.

## Sources

- F. Sanger, S. Nicklen and A. R. Coulson, *DNA sequencing with chain-terminating inhibitors*, Proceedings of the National Academy of Sciences of the USA 74(12) (1977) 5463–5467, <https://doi.org/10.1073/pnas.74.12.5463>, abstract: the method uses the 2′,3′-dideoxy and arabinonucleoside analogues of the normal deoxynucleoside triphosphates, which act as specific chain-terminating inhibitors of DNA polymerase.
- OpenStax, *Biology 2e* (2018), Section 17.3 "Whole-Genome Sequencing", subsection "Strategies used in sequencing projects", <https://openstax.org/books/biology-2e/pages/17-3-whole-genome-sequencing>: the chain termination (dideoxy) method replicates a single-stranded template from a primer with dNTPs mixed with a small proportion of labeled ddNTPs; ddNTPs lack the hydroxyl group at the site where another nucleotide attaches, so each ddNTP incorporated terminates replication, giving many strands that end at different points; Figure 17.13 (the missing 3′ hydroxyl).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 34, "Biotechnology and Human Disease", Section III.C, "Sequencing cloned DNA fragments".
