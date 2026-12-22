# What a return time measures

Let $T$ be a measurable map on a measurable space $X$ preserving a measure $\mu$, and let $A\subseteq X$ be measurable with $0<\mu(A)<\infty$. Here conservativity means that, for every measurable set, almost every point starting there visits it infinitely often. Write $m_A$ for the restriction of $\mu$ to $A$ and $P_A=m_A/\mu(A)$ for its normalisation to a probability. Starting inside $A$ and starting at an arbitrary point of $X$ are different experiments. In particular a system can preserve a probability while some orbits never see the section $A$. For finite $\mu$, let $r$ be the first positive return time on $A$, with value $\infty$ if there is none. Then $\int_A r\,dm_A=\mu\bigl(\bigcup_{n\ge1}T^{-n}A\bigr)$: it is the mass of the points that eventually hit $A$, not necessarily the mass of $X$.

## Expansion

- The positive entrance clock is $r(x)=\min\{j\ge1:T^jx\in A\}$, with value $\infty$ when there is no hit. It is a *return* clock for $x\in A$. For $n\ge1$, its $n$-level is $T^{-n}A\cap\bigcap_{j=1}^{n-1}T^{-j}(X\setminus A)$, so it is measurable. Successive positive visit times count from the initial point and stay infinite after the first missed visit.
- The set $H$ of points visiting $A$ infinitely often satisfies $T^{-1}H=H$. For a conservative system almost every point of $A$ lies in $H$; by taking preimages of the null exceptional set, $H$ agrees up to null sets with the positive sweep $U=\bigcup_{j\ge1}T^{-j}A$. If the system is also ergodic, $H$ is conull in $X$. Finite invariant measure alone guarantees recurrence for almost every point *in the set*, not a conull sweep.
- For finite invariant $\mu$, the level masses satisfy $\mu\{r=n\}=\mu(A\cap\{r\ge n\})$. Indeed $T^{-1}(A^c\cap\{r=n\})=\{r=n+1\}$, so successive differences telescope, and recurrence discards $A\cap\{r=\infty\}$. Summing the levels gives Kac’s identity $\int_A r\,dm_A=\mu(U)$. In a probability space the conditional mean is $\mu(U)/\mu(A)$, not always $1/\mu(A)$: for the identity transformation with $0<\mu(A)<1$, the mean is one.
- In the one- or two-sided left shift with independent, identically distributed letters, take $A$ to specify a letter of probability $p>0$ at one coordinate. Under $P_A$, the next visit has probability $(1-p)^{n-1}p$ at time $n\ge1$, and mean $1/p$ (for $p=1$ the return time is one). The future coordinates are independent of the specified coordinate. This argument does not give a geometric clock for arbitrary cylinder sets that specify several overlapping letters.
- On $A$ put $I(a)=T^{r(a)}a$ when the return is finite, and $I(a)=a$ otherwise. The return branches make $I$ measurable. If $T$ is conservative, $A\cap H$ has full measure in $A$ and every point of $H$ visits $A\cap H$. The restriction of $\mu$ to this invariant $H$ is σ-finite: the sets $H\cap T^{-j}A$, $j\ge1$, cover it and each has measure at most $\mu(A)$. Inducing on that swept system shows that $I$ preserves $m_A$, and hence $P_A$. Neither invertibility nor finite total ambient measure is required.
- In this conservative setting, if $T$ is ergodic then $H$ is conull and the induced probability system is ergodic. Conversely, suppose $I$ is ergodic and the positive sweep $U$ is conull. For a $T$-invariant event $B$ modulo null sets, splitting by return times shows that $A\cap B$ is $I$-invariant. If it is null, so are all its preimages, which cover $B\cap U$ up to null sets. Otherwise apply the same argument to $X\setminus B$. Thus $T$ is ergodic. Without a conull sweep, the section cannot detect a disjoint invariant component.
- If $T$ is ergodic and $\mu$ is a probability, let $r_k(x)$ be the time of the $k$th positive visit. Then $r_k(x)/k\to1/\mu(A)$ for almost every $x\in X$. Apply the pointwise ergodic theorem to $1_A$ and invert the count of visits. Counting an initial visit at time zero instead would change the count by at most one. This limit for individual orbits is not the mean identity for a single return.

## Depends on

- [Recurrence in a measurable set of finite invariant measure](../ae-frequently-mem-of-mem.md)
- [The one-sided shift with its product law](../mixing/measure-preserving-shift.md)
- [The bilateral shift](../mixing/two-sided-shift.md)

## Proof depends on

- [σ-finiteness on the swept part, to apply the induction theorem](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Independence of a cylinder from later coordinates in a product shift](../mixing/measure-cylinder-inter-preimage-iterate.md)
- [Birkhoff’s pointwise theorem in the ergodic probability case](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)

## Sources

- R. Zweimüller, [*Surrey Notes on Infinite Ergodic Theory*, §2, pp. 7–10](https://mat.univie.ac.at/~zweimueller/MyPub/SurreyNotes.pdf#page=7), Propositions 3(iii) and 4(i, iii), and Remark 1. Proposition 4 gives preservation of the restricted measure and descent of ergodicity on a finite-measure sweep-out section. For the converse, the proof of Proposition 3(iii) tests an ambient invariant set on its visits to the section. Restricting first to $H$ distinguishes these claims from a claim that every positive-measure section sweeps a nonergodic space.
- [Yves Benoist and Frédéric Paulin, *Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), Exercise E.4.22, pp.35–36, for the ergodic return-time formula.
- [Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 version, §§1.1–1.2, Theorems 1.1 and 1.2 (pp.31–34), E.6 (p.35), E.8 (p.40) and E.17(1–3) (pp.67–68). Theorem 1.2 uses the measure of points with a positive hit, without assuming ergodicity.
- [Orsay M2, 2024–25 ergodic-theory sheet 1](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024.pdf), Exercises 2 and 4, p.1, on the cylinder clock and the induced system; the [English sheet](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024_en.pdf) is the same pair of examples.
