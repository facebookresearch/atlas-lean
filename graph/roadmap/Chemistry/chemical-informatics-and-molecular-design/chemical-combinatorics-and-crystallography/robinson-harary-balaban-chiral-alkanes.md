# Robinson-Harary-Balaban Enumeration of Chiral and Achiral Alkanes

The generating functions counting stereoisomeric alkyl radicals and alkanes, with and without distinguishing enantiomers, are determined by explicit Polya-type equations built from tetrahedral cycle indices, which yield the numbers of chiral and achiral alkanes for every carbon count.

Model a stereoisomer of $\mathrm{C}_n\mathrm{H}_{2n+2}$ as a tree on $n$ carbon vertices of degree at most 4, completed by hydrogens, with each carbon carrying a tetrahedral arrangement of its four substituents; two such structures are the same stereoisomer if related by a proper rotation, and enantiomers if related by an improper isometry. A stereoradical is a monosubstituted alkane $\mathrm{C}_n\mathrm{H}_{2n+1}X$ with $n\geq1$, together with the empty radical (a hydrogen) for $n=0$. Let $s(x)=\sum_{n\geq0}s_nx^n$ count stereoradicals with $n$ carbons (enantiomers distinct), $g(x)=\sum_ng_nx^n$ count achiral ones, $A(x)$ count stereo-alkanes with enantiomers distinct, and $A^{*}(x)$ count alkanes with each enantiomeric pair counted once. Write $s_k=s(x^k)$ and $g_k=g(x^k)$.

**Theorem.** The formal power series $s$ and $g$ are the unique solutions with constant term 1 of

$$
s=1+\frac{x}{3}\bigl(s^3+2s_3\bigr),\qquad g=1+x\,g\,s_2,
$$

and, with $Z_T=\frac{1}{12}\bigl(s^4+3s_2^2+8s\,s_3\bigr)$ and $Z_{T_d}=\frac{1}{24}\bigl(s^4+3s_2^2+8s\,s_3+6g^2s_2+6s_4\bigr)$,

$$
A=x\,Z_T-\frac{1}{2}\bigl((s-1)^2-(s_2-1)\bigr),
$$

$$
A^{*}=x\,Z_{T_d}-\frac{1}{4}\bigl((s-1)^2+2(s_2-1)+(g-1)^2\bigr)+(s_2-1).
$$

The numbers of chiral alkane pairs and of achiral alkanes with $n$ carbons are the coefficients of $x^n$ in $A-A^{*}$ and $2A^{*}-A$ respectively, and $s(x)-1$ and $\frac{1}{2}(s(x)+g(x))-1$ count monosubstituted alkanes with and without distinguishing enantiomers. Explicitly $A=x+x^2+x^3+2x^4+3x^5+5x^6+11x^7+24x^8+55x^9+\cdots$ and $2A^{*}-A=x+x^2+x^3+2x^4+3x^5+5x^6+7x^7+14x^8+21x^9+\cdots$.

## Context

Counting stereoisomers, rather than constitutional isomers, is the chemically relevant enumeration problem; this work extended Polya's and Cayley's alkane counts to three-dimensional structure and showed how the rotation and full tetrahedral groups separate chiral from achiral molecules.

## Depends on

None.

## Proof depends on

None.

## Expansion

A stereoradical is a carbon bearing an ordered-up-to-rotation triple of stereoradicals around the free valence, so Polya's theorem for the cyclic group $C_3$ gives the first equation. A radical is achiral exactly when one substituent is achiral and the other two are mirror images of each other, the configuration being unique given the substituent on the mirror plane, which gives the second equation. For alkanes, the dissimilarity identity, that for any group acting on a finite tree the numbers of vertex orbits, edge orbits and edge orbits reversed by some element satisfy $v-e+i=1$, is applied with the rotation group and with the full symmetry group; carbon-rooted counts are $x\,Z_T$ and $x\,Z_{T_d}$, where improper operations act on substituents by mirror imaging, and bond-rooted counts come from Burnside's lemma for the groups of order 2 and 4 acting on the two ends of a bond. Key sub-lemmas are Polya's enumeration theorem with a mirror-twisted action, the dissimilarity identity for group actions on trees, and existence and uniqueness of power-series solutions of the radical equations.

## Sources

- [R. W. Robinson, F. Harary, A. T. Balaban, The numbers of chiral and achiral alkanes and monosubstituted alkanes, Tetrahedron 32 (1976) 355-361](https://doi.org/10.1016/0040-4020%2876%2980049-X)
