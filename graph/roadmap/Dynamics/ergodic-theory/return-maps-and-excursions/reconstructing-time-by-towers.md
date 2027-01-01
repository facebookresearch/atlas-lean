# Recovering the original clock from a tower

Let $T$ be an invertible, bimeasurable, ergodic transformation preserving a probability $\mu$, and let $A$ be measurable with $\mu(A)>0$. On the recurrent part of $A$, write $r(a)$ for the first positive return time and $I(a)=T^{r(a)}a$ for the induced map. The tower over $I$ of height $r$ reconstructs the original system modulo null sets: its isomorphism sends the level point $(a,j)$ to $T^j a$ for $0\le j<r(a)$. Level $j$ carries the restriction of $\mu$ to $\{a\in A:r(a)>j\}$. In particular level zero has mass $\mu(A)$, whereas its conditional law is $\mu|_A/\mu(A)$.

## Expansion

- Prove that under the hypotheses and notation of [tower measurability](kakutani-transformation-measurable.md), $S_h$ is invertible when $h$ is finite everywhere (not covered in Paulin, 2026–27, Exercise E.18(1), pp. 68–69).
- Prove that $S_h^{-1}(y,0)=(S^{-1}y,h(S^{-1}y)-1)$ when $h$ is finite everywhere (not covered in Paulin, 2026–27, Exercise E.18(1), pp. 68–69).
- Prove that a measurable height finite $P$-almost everywhere is finite on an $S$-invariant $P$-conull subset of $Y$ (not covered in Paulin, 2026–27, correction of Exercise E.18(2), p. 77).
- Prove that the first positive return time of $(y,0)$ to $Y\times\{0\}$ is $h(y)$ whenever $h(y)<\infty$ (stated without proof in Paulin, 2026–27, correction of Exercise E.18(3), p. 77).
- Prove that the [induced transformation](return-clock-and-section-law.md) on $Y\times\{0\}$ is $S$ under $(y,0)\mapsto y$, modulo null sets (stated without proof in Paulin, 2026–27, correction of Exercise E.18(3), p. 77).
- Prove that for $Q_h$ [given by the invariant-probability theorem](kakutani-tower-probability.md), ergodicity of $(Y_h,Q_h,S_h)$ implies ergodicity of $(Y,P,S)$ (not covered in Paulin, 2026–27, Exercise E.18(3), p. 69).
- Prove that $\int_A r\,dP_A=1/\mu(A)$ (not covered in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that a probability-preserving endomorphism can have distinct tower level points with the same image under $(a,j)\mapsto T^ja$ (not covered in Paulin, 2026–27, Exercise E.18(4), p. 69).
- Define for an invertible [mixing](../mixing/is-mixing.md) probability system $(Y,P,S)$ and an integer $n\ge2$, the constant-height tower on $Y_n=Y\times\{0,\ldots,n-1\}$ by $S_n(y,j)=(y,j+1)$ for $j<n-1$ and $S_n(y,n-1)=(Sy,0)$ (Paulin, 2026–27, Exercise E.18, pp. 68–69, with height function $\tau\equiv n$).
- Prove that the first-return system of $S_n$ on $Y\times\{0\}$ is mixing (not covered in Paulin, 2026–27, Exercise E.18(3), p. 69).
- Prove that for $Q_n$ [given by the invariant-probability theorem](kakutani-tower-probability.md) and $B=Y\times\{0\}$, every integer $k\ge0$ satisfies $Q_n(B\cap S_n^{-k}B)=1/n$ if $n\mid k$ and $Q_n(B\cap S_n^{-k}B)=0$ otherwise (not covered in Paulin, 2026–27, Exercise E.18(3), p. 69).
- Prove that $(Y_n,Q_n,S_n)$ is not mixing (not covered in Paulin, 2026–27, Exercise E.18(3), p. 69).
- Define $C:Y_n\to Y_n$ by $C(y,j)=(y,j+1)$ for $j<n-1$ and $C(y,n-1)=(y,0)$ (Orsay M2 homework, 2024, Part I, p. 1).
- Prove that the first-return transformation of $C$ on $B$ is the identity (not covered in Paulin, 2026–27, Exercise E.18(3), p. 69).
- Prove that $(Y_n,Q_n,C)$ is not ergodic if there is a measurable $E\subseteq Y$ with $0<P(E)<1$ (not covered in Paulin, 2026–27, Exercise E.18(3), p. 69).
- Prove that the first-return system of $C$ on $B$ is not mixing if there is a measurable $E\subseteq Y$ with $0<P(E)<1$ (not covered in Paulin, 2026–27, Exercise E.18(3), p. 69).
- Define a row-stochastic transition matrix $\pi$ on $F=\{a,u,b,v\}$ with positive entries exactly on $a\to u$, $u\to u$, $u\to b$, $b\to v$, and $v\to a$ (Orsay M2, 2024–25, sheet 4, Exercise 4, p. 1).
- Prove that $\pi$ has a stationary probability vector $\nu=(\nu_s)_{s\in F}$ ([A finite stochastic matrix has a stationary probability distribution](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-stationary.md)).
- Define the weight $W(s_0,\ldots,s_m)=\nu_{s_0}\prod_{i=1}^{m}\pi_{s_{i-1},s_i}$ of a finite word with $m\ge0$, with empty product equal to $1$, and its cylinder $C(s_0,\ldots,s_m)=\{\omega\in F^{\mathbb Z}:\omega_i=s_i\text{ for }0\le i\le m\}$ (Paulin, 2026–27, Lemma 6.3, pp. 147–148).
- Prove that $\sum_{t\in F}W(s_0,\ldots,s_{m-1},t)=W(s_0,\ldots,s_{m-1})$ for every $m\ge1$ (Paulin, 2026–27, proof of Lemma 6.3, p. 149).
- Prove that $\sum_{t\in F}W(t,s_1,\ldots,s_m)=W(s_1,\ldots,s_m)$ for every $m\ge1$ (Paulin, 2026–27, proof of Lemma 6.3, p. 149).
- Prove that marginalising over the intermediate states between two specified coordinates $\ell\ge1$ steps apart replaces their transitions by the entry of $\pi^\ell$ between those states (not covered in Paulin, 2026–27, Lemma 6.3, pp. 147–148).
- Prove that there is a unique probability $\mathbb P_{\pi,\nu}$ on the product measurable space $F^{\mathbb Z}$, invariant under the left shift $\sigma(\omega)_i=\omega_{i+1}$, with $\mathbb P_{\pi,\nu}(C(s_0,\ldots,s_m))=W(s_0,\ldots,s_m)$ (Paulin, 2026–27, Lemma 6.3 and its proof, pp. 148–149).
- Prove that the directed transition graph of $\pi$ is irreducible (not covered in Orsay M2, 2024–25, sheet 4, Exercise 4, p. 1).
- Prove that the directed transition graph of $\pi$ is aperiodic (not covered in Orsay M2, 2024–25, sheet 4, Exercise 4, p. 1).
- Prove that for words $(s_0,\ldots,s_m)$ and $(t_0,\ldots,t_q)$ with $m,q\ge0$ and an integer $k>m$, their cylinders satisfy $\mathbb P_{\pi,\nu}(C(s_0,\ldots,s_m)\cap\sigma^{-k}C(t_0,\ldots,t_q))=W(s_0,\ldots,s_m)(\pi^{k-m})_{s_m,t_0}\prod_{i=1}^{q}\pi_{t_{i-1},t_i}$ (not covered in Paulin, 2026–27, Lemma 6.3, pp. 147–148).
- Prove that the joint probability of these two word cylinders tends to the product of their probabilities as $k\to\infty$ (not covered in Orsay M2, 2024–25, sheet 4, Exercise 4(1), p. 1).
- Prove that every measurable event in $F^{\mathbb Z}$ can be approximated in $\mathbb P_{\pi,\nu}$-measure by finite unions of cylinders specified on arbitrary finite sets of integer coordinates (not covered in Paulin, 2026–27, Lemma 6.3, pp. 147–148).
- Define $\Sigma_\pi=\{\omega\in F^{\mathbb Z}:\pi_{\omega_i,\omega_{i+1}}>0\text{ for every }i\in\mathbb Z\}$ (Paulin, 2026–27, Lemma 6.3, pp. 147–148).
- Prove that $\nu_s>0$ for every $s\in F$ (Paulin, 2026–27, Lemma 6.2(2) and its proof, p. 147).
- Prove that $\mathbb P_{\pi,\nu}(\Sigma_\pi)=1$ (Paulin, 2026–27, Lemma 6.3 and its proof, pp. 148–149).
- Prove that $(\Sigma_\pi,\mathbb P_{\pi,\nu}|_{\Sigma_\pi},\sigma|_{\Sigma_\pi})$ is mixing (stated without proof in Orsay M2, 2024–25, sheet 4, Exercise 4(1), p. 1).
- Define $[s]=\{\omega\in\Sigma_\pi:\omega_0=s\}$ for $s\in F$, $M=[a]\cup[b]$, and the [induced probability system](return-clock-and-section-law.md) $(M,\mathbb P_M,I)$ of $\sigma$ on $M$ (Orsay M2, 2024–25, sheet 4, Exercise 4(2), p. 1).
- Prove that $\mathbb P_M$-almost every path in $M$ returns to $M$ infinitely often ([Recurrence in a measurable set of finite invariant measure](../ae-frequently-mem-of-mem.md)).
- Prove that visits to $M$ alternate between $[a]$ and $[b]$ on the recurrent part of $M$ (not covered in Orsay M2, 2024–25, sheet 4, Exercise 4(2), p. 1).
- Prove that $\mathbb P_M([a])=\mathbb P_M([b])=1/2$ (not covered in Orsay M2, 2024–25, sheet 4, Exercise 4(2), p. 1).
- Prove that $\mathbb P_M([a]\cap I^{-k}[a])=0<\mathbb P_M([a])^2=1/4$ for every positive odd integer $k$ (not covered in Orsay M2, 2024–25, sheet 4, Exercise 4(2), p. 1).
- Prove that $(M,\mathbb P_M,I)$ is not mixing (stated without proof in Orsay M2, 2024–25, sheet 4, Exercise 4(2), p. 1).
- Prove that a path in $[a]$ with no positive return to $M$ belongs to $[a]\cap I^{-k}[a]$ for every $k\ge0$ if $I$ is defined as the identity on such paths (not covered in Orsay M2, 2024–25, sheet 4, Exercise 4(2), p. 1).
- Prove that paths in $M$ with no positive return to $M$ have $\mathbb P_M$-measure zero (not covered in Orsay M2, 2024–25, sheet 4, Exercise 4(2), p. 1).
- Let $S$ be an invertible, bimeasurable probability-preserving transformation on $(Y,P)$ and let $h:Y\to\{1,2,\ldots\}$ be measurable and integrable. The tower consists of $(y,j)$ for $0\le j<h(y)$, with the trace of the product $\sigma$-algebra. Below the top, send $(y,j)$ to $(y,j+1)$; at the top, send it to $(Sy,0)$. This is measurable and invertible: the predecessor of $(y,0)$ is $(S^{-1}y,h(S^{-1}y)-1)$. A height finite only almost everywhere may be restricted to an invariant conull set first.
- The unique invariant probability on the tower whose conditional level-zero law is $P$ assigns $D$ the mass $\bigl(\int h\,dP\bigr)^{-1}\int_Y\sum_{0\le j<h(y)}1_D(y,j)\,dP(y)$. Each level copies exactly the part of the base law that reaches it; summing all levels forces the normalising factor. The base has mass $1/\int h\,dP$. Its first return is $S$ after $h(y)$ steps, and tower ergodicity is equivalent to base ergodicity.
- Conversely let $T$ be an invertible, bimeasurable ergodic transformation of a probability space $(X,\mu)$, and $A$ measurable with $\mu(A)>0$. Its tower over $(A,P_A,I)$, of height the positive return time $r$, is isomorphic to $T$ modulo null sets via $(a,j)\mapsto T^j a$. Almost every full orbit visits $A$ infinitely often in both time directions. The last visit at or before time zero gives a unique measurable inverse level by level. Kac’s identity gives the base mass $\mu(A)$. Colliding pasts prevent this argument for a general endomorphism.
- For constant height $h=n\ge2$ over an invertible mixing probability transformation $S$, the tower is ergodic and its level-zero return mixes, but the tower does not mix: the intersection of level zero with its $k$-step preimage has mass $1/n$ for $n\mid k$ and zero otherwise. This uses $S$ **at the wrap**. Cycling the level while fixing $y$ at every step makes the return the identity; over a base with an event of probability strictly between zero and one, that construction is neither ergodic nor mixing on return.
- Mixing can also fail in the other direction. Take a row-stochastic matrix on $a,u,b,v$ with positive entries exactly at $a\to u$, $u\to u$, $u\to b$, $b\to v$, $v\to a$. Choose a stationary probability vector. The Markov probabilities on finite windows are consistent: summing out the right endpoint uses the row sums, summing out the left uses stationarity, and a gap in a window uses the corresponding power of the transition matrix. The resulting two-sided path measure is stationary because shifting a window does not change its probability. The chain is irreducible and has a loop, so its transition powers converge to stationarity. For two word cylinders separated by a gap, the Markov cylinder formula joins the last state of the first word to the first state of the second by an entry of the corresponding transition power. As the gap grows, their joint probability tends to the product; stationarity allows the windows to be shifted, and approximation in measure by finite unions of cylinders gives mixing for all measurable events. Write $[s]$ for the event that the time-zero state is $s$. On the conull part of $[a]\cup[b]$ with repeated returns, the two letters alternate. Each half has induced probability $1/2$, but $[a]\cap I^{-k}[a]$ has induced probability zero for every odd $k$, rather than $1/4$. A path that never returns can belong to this intersection under the identity convention; it has no effect on the probabilities.

## Depends on

- [First-return map, invariant section law and sweep](return-clock-and-section-law.md)
- [Isomorphism of systems modulo null sets](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [Mixing as decay of event correlations](../mixing/is-mixing.md)

## Proof depends on

- [Measurability of the Kakutani transformation](kakutani-transformation-measurable.md)
- [The invariant probability of a Kakutani tower](kakutani-tower-probability.md)
- [Ergodicity of a Kakutani tower](kakutani-tower-ergodicity.md)
- [Conjugacy with the first-return tower](return-tower-isomorphism.md)
- [Mixing of a probability system implies ergodicity](../mixing/ergodic.md)
- [A finite stochastic matrix has a stationary probability distribution](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-stationary.md)
- [Extending consistent finite window laws to a two-sided path measure](../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- [Finite-window probabilities from the initial law and the transitions](../../../Probability/markov-chains/finite-dimensional-distributions-of-markov-chain/markov-chain-finite-dimensional-distribu.md)
- [Transition powers of a primitive finite Markov chain](../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)
- [Recurrence in a measurable set of finite invariant measure](../ae-frequently-mem-of-mem.md)

## Sources

- [Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 version, E.18 (pp. 68–69) for the return tower; [Lemmas 6.2–6.3, pp. 147–148](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=147), for the stationary vector and the two-sided Markov path law, and Proposition 6.5 (p. 151) and E.46 (p. 158) for mixing and the marked-state example.
- [Orsay M2 ergodic theory, 2024–25, sheet 1](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024.pdf), Exercise 5, pp.1–2; [sheet 4](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), Exercise 4, p.1. In the latter example the transition law must give positive probability to the specified edges.
- [Orsay M2 homework, 2024–25](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/DM_TheoErg2024.pdf), Part I, p.1 (also in [English](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/DM_TheoErg2024_en.pdf)). The displayed map there does not change the base point. The constant-height tower above gives the intended mixing return with the required change at its top.
