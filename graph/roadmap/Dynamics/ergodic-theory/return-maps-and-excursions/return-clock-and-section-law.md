# What a return time measures

Let $T$ be a measurable map on a measurable space $X$ preserving a measure $\mu$, and let $A\subseteq X$ be measurable with $0<\mu(A)<\infty$. Here conservativity means that, for every measurable set, almost every point starting there visits it infinitely often. Write $m_A$ for the restriction of $\mu$ to $A$ and $P_A=m_A/\mu(A)$ for its normalisation to a probability. Starting inside $A$ and starting at an arbitrary point of $X$ are different experiments. In particular a system can preserve a probability while some orbits never see the section $A$. For finite $\mu$, let $r$ be the first positive return time on $A$, with value $\infty$ if there is none. Then $\int_A r\,dm_A=\mu\bigl(\bigcup_{n\ge1}T^{-n}A\bigr)$: it is the mass of the points that eventually hit $A$, not necessarily the mass of $X$.

## Expansion

- Define the positive entrance time on $X$ by $r(x)=\min\{j\ge1:T^jx\in A\}$ when this set is nonempty and $r(x)=\infty$ otherwise (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Define $A_n=A\cap\{r=n\}$ and $B_n=(X\setminus A)\cap\{r=n\}$ for each integer $n\ge1$ (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that $\mu\{r=n\}=\mu(A_n)+\mu(B_n)$ for $n\ge1$ (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that $\mu(B_n)=\mu(T^{-1}B_n)$ for $n\ge1$ (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that $T^{-1}B_n=\{r=n+1\}$ for $n\ge1$ (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that $\mu\{r=n\}\to0$ as $n\to\infty$ when $\mu(X)<\infty$ (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that $\mu\{r=n\}=\sum_{k\ge n}\mu(A_k)$ for $n\ge1$ when $\mu(X)<\infty$ (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that $\sum_{k\ge n}\mu(A_k)=\mu(A\cap\{n\le r<\infty\})$ for $n\ge1$ (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that $\mu(A\cap\{r=\infty\})=0$ for finite invariant $\mu$ (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that $\mu(A\cap\{n\le r<\infty\})=\mu(A\cap\{r\ge n\})$ for $n\ge1$ when $\mu(X)<\infty$ (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that the positive sweep $U=\bigcup_{j\ge1}T^{-j}A$ satisfies $\mu(U)=\sum_{n\ge1}\mu\{r=n\}$ (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that $\int_A r\,dm_A=\sum_{n\ge1}\mu(A\cap\{r\ge n\})$ (Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that $\{x\in X:r(x)=1\}=T^{-1}A$ and, for integers $n\ge2$, $\{x\in X:r(x)=n\}=T^{-n}A\cap\bigcap_{j=1}^{n-1}T^{-j}(X\setminus A)$ (not covered in Paulin, 2026–27, Exercise E.17, correction (1), p. 74).
- Prove that every positive entrance level $\{x\in X:r(x)=n\}$, $n\ge1$, is measurable (not covered in Paulin, 2026–27, Exercise E.17, correction (1), p. 74).
- Define $r_k(x)$, for $x\in X$ and integers $k\ge1$, as the $k$th smallest element of $\{j\ge1:T^jx\in A\}$, with value $\infty$ if that set has fewer than $k$ elements (Paulin, 2026–27, Exercise E.17, correction (3), p. 75).
- Define $H=\{x\in X:T^jx\in A\text{ for infinitely many integers }j\ge1\}$ (Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that $T^{-1}H=H$ (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that $\mu(A\setminus H)=0$ when $T$ is conservative (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that $\mu(H\mathbin{\triangle}U)=0$ when $T$ is conservative, by taking preimages of the null set $A\setminus H$ (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that $H$ is conull for an ergodic probability-preserving $T$ (Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that $U$ is conull for conservative ergodic $T$ (stated without proof in Zweimüller, 2009, Section 2, Remark 1, p. 10).
- Prove that for a probability measure and $T=\operatorname{id}_X$ with $0<\mu(A)<1$, the positive sweep is $U=A$ (not covered in Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that for a probability measure and $T=\operatorname{id}_X$ with $0<\mu(A)<1$, $\int_A r\,dP_A=1$, so that the conditional mean $\mu(U)/\mu(A)$ need not be $1/\mu(A)$ (not covered in Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Prove that in the [one-sided](../mixing/measure-preserving-shift.md) shift with independent identically distributed letters and product probability measure $\mu$, for $A=\{x:x_0=a\}$ and $p=\mu(A)>0$, the return law under $P_A$ is $P_A(r=1)=p$ and $P_A(r=n)=p(1-p)^{n-1}$ for every integer $n\ge2$ (Paulin, 2026–27, Exercise E.6, correction, (12), p. 35).
- Prove that in the [bilateral](../mixing/two-sided-shift.md) shift with independent identically distributed letters and product probability measure $\mu$, for $A=\{x:x_0=a\}$ and $p=\mu(A)>0$, the return law under $P_A$ is $P_A(r=1)=p$ and $P_A(r=n)=p(1-p)^{n-1}$ for every integer $n\ge2$ (stated without proof in Paulin, 2026–27, Exercise E.6, correction, p. 35).
- Prove that in these product shifts the specified coordinate is [independent of the future coordinates](../mixing/measure-cylinder-inter-preimage-iterate.md) (Paulin, 2026–27, Exercise E.6, correction, p. 35).
- Prove that for the one-letter section in the one-sided shift, $\int_A r\,dP_A=1/p$ (Paulin, 2026–27, Exercise E.6, correction, pp. 35–36).
- Prove that for the one-letter section in the bilateral shift, $\int_A r\,dP_A=1/p$ (stated without proof in Paulin, 2026–27, Exercise E.6, correction, p. 35).
- Prove that independent identically distributed letters do not force the return time of a cylinder specifying several overlapping letters to have a geometric law (not covered in Paulin, 2026–27, Theorem 1.2, pp. 33–34).
- Define $I:A\to A$ by $I(a)=T^{r(a)}a$ for $r(a)<\infty$ and $I(a)=a$ for $r(a)=\infty$ (Paulin, 2026–27, Exercise E.17, correction (1), p. 74).
- Prove that $I$ is measurable (Paulin, 2026–27, Exercise E.17, correction (1), p. 74).
- Prove that every point of $H$ has a positive visit to $A\cap H$ (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that $H=\bigcup_{j\ge1}(H\cap T^{-j}A)$ (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that $\mu(H\cap T^{-j}A)\le\mu(A)$ for every integer $j\ge1$ (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that the restriction of $\mu$ to $H$ is [σ-finite](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that on the swept system $H$, $I|_{A\cap H}$ preserves $\mu|_{A\cap H}$ (stated without proof in Zweimüller, 2009, Section 2, Proposition 4(i), p. 9).
- Prove that for conservative $T$, $I$ preserves $m_A$ without assuming invertibility or $\mu(X)<\infty$ (not covered in Paulin, 2026–27, Exercise E.17, correction (1), p. 74).
- Prove that preservation of $m_A$ by $I$ implies preservation of $P_A$ (Paulin, 2026–27, Exercise E.17, correction (1), p. 74).
- Prove that if $T|_H$ is ergodic, then $I|_{A\cap H}$ is ergodic for $\mu|_{A\cap H}$ (stated without proof in Zweimüller, 2009, Section 2, Proposition 4(iii), p. 9).
- Prove that for conservative ergodic $T$, the induced probability system $(A,P_A,I)$ is ergodic (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that for a measurable $B\subseteq X$ with $\mu(T^{-1}B\mathbin{\triangle}B)=0$, $\mu(I^{-1}(A\cap B)\mathbin{\triangle}(A\cap B))=0$ in the conservative setting (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that if $\mu(A\cap B)=0$, then $\mu(T^{-j}(A\cap B))=0$ for every integer $j\ge1$ (Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that for a measurable $B\subseteq X$ invariant under $T$ modulo null sets, $B\cap U$ agrees modulo null sets with $\bigcup_{j\ge1}T^{-j}(A\cap B)$ (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that if $I$ is ergodic and $A\cap B$ is invariant under $I$ modulo null sets with $\mu(A\cap B)>0$, then $\mu(A\setminus B)=0$ (Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that for conservative $T$, if $I$ is ergodic and $U$ is conull, then $T$ is ergodic: for $B$ invariant under $T$ modulo null sets, the preceding steps give $\mu(B)=0$ when $\mu(A\cap B)=0$ and otherwise, applied to $X\setminus B$, $\mu(X\setminus B)=0$ (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that ergodicity of $I$ need not imply ergodicity of $T$ when $U$ is not conull (not covered in Paulin, 2026–27, Exercise E.17, correction (2), p. 74).
- Prove that for ergodic probability-preserving $T$, $r_k(x)/k\to1/\mu(A)$ for $\mu$-almost every $x\in X$ (Paulin, 2026–27, Exercise E.17, correction (3), p. 75). This limit for individual orbits is not the mean identity for a single return.
- Prove that for ergodic probability-preserving $T$, the positive visit count $N_n(x)=\sum_{j=1}^n1_A(T^jx)$ satisfies $N_n(x)/n\to\mu(A)$ almost everywhere (not covered in Paulin, 2026–27, Exercise E.17, correction (3), p. 75).
- Prove that $N_n(x)/n\to\mu(A)>0$ implies $r_k(x)/k\to1/\mu(A)$ (not covered in Paulin, 2026–27, Exercise E.17, correction (3), p. 75).
- Prove that including the visit at time zero changes $N_n(x)$ by at most one (not covered in Paulin, 2026–27, Exercise E.17, correction (3), p. 75).

## Depends on

- [Recurrence in a measurable set of finite invariant measure](../ae-frequently-mem-of-mem.md)
- [The one-sided shift with its product law](../mixing/measure-preserving-shift.md)
- [The bilateral shift](../mixing/two-sided-shift.md)

## Proof depends on

- [σ-finiteness on the swept part, to apply the induction theorem](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Independence of a cylinder from later coordinates in a product shift](../mixing/measure-cylinder-inter-preimage-iterate.md)
- [Birkhoff’s pointwise theorem in the ergodic probability case](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [An invariant measure reconstructed from a finite section](invariant-measure-from-induced-map.md)
- [Return tails and entrance levels](return-tails-and-entrance-levels.md)

## Sources

- R. Zweimüller, [*Surrey Notes on Infinite Ergodic Theory*, §2, pp. 7–10](https://mat.univie.ac.at/~zweimueller/MyPub/SurreyNotes.pdf#page=7), Propositions 3(iii) and 4(i, iii), and Remark 1. Proposition 4 gives preservation of the restricted measure and descent of ergodicity on a finite-measure sweep-out section. For the converse, the proof of Proposition 3(iii) tests an ambient invariant set on its visits to the section. Restricting first to $H$ distinguishes these claims from a claim that every positive-measure section sweeps a nonergodic space.
- [Yves Benoist and Frédéric Paulin, *Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), Exercise E.4.22, pp.35–36, for the ergodic return-time formula.
- [Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 version, §§1.1–1.2, Theorems 1.1 and 1.2 (pp.31–34), E.6 (p.35), E.8 (p.40) and E.17(1–3) (pp.67–68). Theorem 1.2 uses the measure of points with a positive hit, without assuming ergodicity.
- [Orsay M2, 2024–25 ergodic-theory sheet 1](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024.pdf), Exercises 2 and 4, p.1, on the cylinder clock and the induced system; the [English sheet](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024_en.pdf) is the same pair of examples.
