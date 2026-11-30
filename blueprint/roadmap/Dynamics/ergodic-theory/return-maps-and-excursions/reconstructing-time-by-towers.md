# Recovering the original clock from a tower

Let $T$ be an invertible, bimeasurable, ergodic transformation preserving a probability $\mu$, and let $A$ be measurable with $\mu(A)>0$. On the recurrent part of $A$, write $r(a)$ for the first positive return time and $I(a)=T^{r(a)}a$ for the induced map. The tower over $I$ of height $r$ reconstructs the original system modulo null sets: its isomorphism sends the level point $(a,j)$ to $T^j a$ for $0\le j<r(a)$. Level $j$ carries the restriction of $\mu$ to $\{a\in A:r(a)>j\}$. In particular level zero has mass $\mu(A)$, whereas its conditional law is $\mu|_A/\mu(A)$.

## Expansion

- Let $S$ be an invertible, bimeasurable probability-preserving transformation on $(Y,P)$ and let $h:Y\to\{1,2,\ldots\}$ be measurable and integrable. The tower consists of $(y,j)$ for $0\le j<h(y)$, with the trace of the product $\sigma$-algebra. Below the top, send $(y,j)$ to $(y,j+1)$; at the top, send it to $(Sy,0)$. This is measurable and invertible: the predecessor of $(y,0)$ is $(S^{-1}y,h(S^{-1}y)-1)$. A height finite only almost everywhere may be restricted to an invariant conull set first.
- The unique invariant probability on the tower whose conditional level-zero law is $P$ assigns $D$ the mass $\bigl(\int h\,dP\bigr)^{-1}\int_Y\sum_{0\le j<h(y)}1_D(y,j)\,dP(y)$. Each level copies exactly the part of the base law that reaches it; summing all levels forces the normalising factor. The base has mass $1/\int h\,dP$. Its first return is $S$ after $h(y)$ steps, and tower ergodicity is equivalent to base ergodicity.
- Conversely let $T$ be an invertible, bimeasurable ergodic transformation of a probability space $(X,\mu)$, and $A$ measurable with $\mu(A)>0$. Its tower over $(A,P_A,I)$, of height the positive return time $r$, is isomorphic to $T$ modulo null sets via $(a,j)\mapsto T^j a$. Almost every full orbit visits $A$ infinitely often in both time directions. The last visit at or before time zero gives a unique measurable inverse level by level. Kac’s identity gives the base mass $\mu(A)$. Colliding pasts prevent this argument for a general endomorphism.
- For constant height $h=n\ge2$ over an invertible mixing probability transformation $S$, the tower is ergodic and its level-zero return mixes, but the tower does not mix: the intersection of level zero with its $k$-step preimage has mass $1/n$ for $n\mid k$ and zero otherwise. This uses $S$ **at the wrap**. Cycling the level while fixing $y$ at every step makes the return the identity; over a base with an event of probability strictly between zero and one, that construction is neither ergodic nor mixing on return.
- Mixing can also fail in the other direction. Take the stationary bilateral Markov shift on $a,u,b,v$ with positive transitions exactly $a\to u$, $u\to u$, $u\to b$, $b\to v$, $v\to a$. The chain is irreducible and has a loop, so its transition powers converge to stationarity. For two word cylinders separated by a gap, the Markov cylinder formula joins the last state of the first word to the first state of the second by an entry of the corresponding transition power. As the gap grows, their joint probability tends to the product; stationarity allows the windows to be shifted, and approximation in measure by finite unions of cylinders gives mixing for all measurable events. Write $[s]$ for the event that the time-zero state is $s$. On the conull part of $[a]\cup[b]$ with repeated returns, the two letters alternate. Each half has induced probability $1/2$, but $[a]\cap I^{-k}[a]$ has induced probability zero for every odd $k$, rather than $1/4$. A path that never returns can belong to this intersection under the identity convention; it has no effect on the probabilities.

## Depends on

- [First-return map, invariant section law and sweep](return-clock-and-section-law.md)
- [Isomorphism of systems modulo null sets](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [Mixing as decay of event correlations](../mixing/is-mixing.md)

## Proof depends on

- [Mixing of a probability system implies ergodicity](../mixing/ergodic.md)
- [Finite-window probabilities from the initial law and the transitions](../../../Probability/markov-chains/finite-dimensional-distributions-of-markov-chain/markov-chain-finite-dimensional-distribu.md)
- [Transition powers of a primitive finite Markov chain](../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)

## Sources

- [Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 version, E.18 (pp.68–69) and E.46 (p.158), with Proposition 6.5 (p.151), for towers and the marked-state example.
- [Orsay M2 ergodic theory, 2024–25, sheet 1](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024.pdf), Exercise 5, pp.1–2; [sheet 4](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), Exercise 4, p.1. In the latter example the transition law must give positive probability to the specified edges.
- [Orsay M2 homework, 2024–25](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/DM_TheoErg2024.pdf), Part I, p.1 (also in [English](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/DM_TheoErg2024_en.pdf)). The displayed map there does not change the base point. The constant-height tower above gives the intended mixing return with the required change at its top.
