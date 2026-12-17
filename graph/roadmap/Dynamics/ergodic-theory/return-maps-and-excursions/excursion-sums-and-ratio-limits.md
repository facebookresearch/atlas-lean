# Comparing orbit sums by counting excursions

Let $T$ preserve a $\sigma$-finite measure $\mu$ and be conservative and ergodic. Choose a measurable section $A$ with $0<\mu(A)<\infty$. For a real observable $f$ write $S_nf(x)=\sum_{j=0}^{n-1}f(T^jx)$ and $N_n=S_n1_A$. If $\mu(X)=\infty$ there is no ambient probability to use in the usual law of averages. The visits counted by $N_n$ provide a clock on which a probability ergodic theorem does apply. For every fixed pair of real functions $f,g\in L^1(\mu)$ with $\int_X g\,d\mu\ne0$, the denominator $S_ng(x)$ is eventually nonzero and $S_nf(x)/S_ng(x)$ tends to $(\int_X f\,d\mu)/(\int_X g\,d\mu)$ for almost every $x$.

## Expansion

- Prove that the successive return times to $A$ satisfy $r_0=0$ and $r_{k+1}-r_k=r\circ I^k$ on $A$ for every $k\ge0$, where $I$ is the induced map and $r$ the first return time (Zweimüller, 2009, Section 3, (3.6), p. 14).
- Prove that if $a\in A$ and $r_k(a)<n\le r_{k+1}(a)$ for some $k\ge0$, then $N_n(a)=k+1$ (Zweimüller, 2009, Section 3, proof of Theorem 3(iii), p. 15).
- Prove that if $B\subseteq A$ is measurable, $a\in A$ and $r_k(a)<n\le r_{k+1}(a)$ for some $k\ge0$, then $S_n1_B(a)=\sum_{j=0}^{k}1_B(I^ja)$ (not covered in Zweimüller, 2009, Section 3, p. 15).
- Prove that for nonnegative $f\in L^1(\mu)$, with $r_m$ the time of the $m$th return to $A$, $S_{r_m}f/m\to(\int_X f\,d\mu)/\mu(A)$ for almost every point of $A$ (Zweimüller, 2009, Section 3, proof of Theorem 3(ii), (3.13), p. 15).
- Prove that for nonnegative $f\in L^1(\mu)$, $S_nf/N_n\to(\int_X f\,d\mu)/\mu(A)$ for almost every point of $A$ (Zweimüller, 2009, Section 3, proof of Theorem 3(iii), pp. 15–16).
- Prove that for nonnegative $f\in L^1(\mu)$ the convergence $S_nf/N_n\to(\int_X f\,d\mu)/\mu(A)$ holds for almost every point of $X$ (Zweimüller, 2009, Section 3, proof of Theorem 3(i), p. 15).
- Prove that for real $f\in L^1(\mu)$ the sum of $f$ over one excursion from $A$ is integrable on $A$, being dominated by the sum of $|f|$ over that excursion (not covered in Zweimüller, 2009, Section 3, Lemma 2, pp. 14–15).
- Prove that for real $f\in L^1(\mu)$, $S_nf/N_n\to(\int_X f\,d\mu)/\mu(A)$ for almost every point of $X$ (not covered in Zweimüller, 2009, Section 3, Theorem 3, p. 13).
- Prove that if real sequences satisfy $u_n\to u$ and $v_n\to v$ with $v\ne0$, then $v_n\ne0$ for all large $n$ and $u_n/v_n\to u/v$ (not covered in Zweimüller, 2009, Section 3, Theorem 3, p. 13).
- Prove that when $\mu$ is a probability measure the ratio limit follows from the two pointwise ergodic limits of $S_nf/n$ and $S_ng/n$ (stated without proof in Orsay M2 ergodic theory homework 2024–25, Part II(1), p. 1).
- Prove that real sequences $u_n,v_n$ with $u_n\to0$ and $v_n\to0$ need not have $u_n/v_n$ convergent (not covered in Zweimüller, 2009, Section 3, Theorem 3, p. 13).

## Depends on

- [What it means for the invariant measure to be σ-finite](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Return times, invariant section probability and induced ergodicity](return-clock-and-section-law.md)

## Proof depends on

- [Pointwise convergence for an integrable real observable on an ergodic probability system](../birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Summing an observable over one excursion](induced-function.md)
- [Induced sums and the occupation identity](induced-sums-and-occupation.md)

## Sources

- R. Zweimüller, [*Surrey Notes on Infinite Ergodic Theory*, §3, Lemma 2, pp. 14–15](https://mat.univie.ac.at/~zweimueller/MyPub/SurreyNotes.pdf#page=14): integrating the sum over one excursion against the restricted measure recovers the ambient integral. Its mean under the section probability therefore has the additional factor $1/\mu(A)$.
- [Orsay M2 ergodic theory, 2024–25 homework](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/DM_TheoErg2024.pdf), Part II(1–4), pp.1–2; [English version](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/DM_TheoErg2024_en.pdf). The intermediate comparison for a set disjoint from the section is in II(4b); the last step allows a signed denominator of nonzero integral.
- [Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 version, Theorem 1.2 (pp.33–34), Theorem 2.2 (pp.40–43), E.17 (pp.67–68) and the setup of E.51 (p.166). The worked route through excursions comes from the homework, not the E.51 heading alone.
