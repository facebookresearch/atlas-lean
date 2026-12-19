# Weighted superhedging bound under a reference measure

**Theorem (Bouchard and Nutz, proof of Lemma A.3, pp. 856–857).** Let $(\Omega,\mathcal F)$ be a measurable space, let $T\ge 1$ and $d\ge 1$ be integers, and let $S=(S_t)_{t=0}^T$ be an $\mathbb R^d$-valued process adapted to a filtration $(\mathcal F_t)_{t=0}^T$ on this space. Let $P_*$ be a probability measure equivalent to a probability measure under which $S-S_0$ is a local martingale. Let $\varphi\ge 1$ be a real random variable with $E_{P_*}[\varphi]<\infty$, and let $f$ be a real random variable with $|f|\le\varphi$. Write $\pi_{P_*}(f)$ for the infimum, taken in $(-\infty,+\infty]$ with $\inf\varnothing=+\infty$, of initial amounts $x\in\mathbb R$ for which some strategy $H=(H_t)_{t=1}^T$, with each $H_t$ an $\mathcal F_{t-1}$-measurable $\mathbb R^d$-valued position, satisfies $x+\sum_{t=1}^T H_t\cdot(S_t-S_{t-1})\ge f$ $P_*$-almost surely. Here $\cdot$ denotes the Euclidean inner product on $\mathbb R^d$. Let $\mathcal M_{\varphi}(P_*)$ be the set of probability measures $R$ equivalent to $P_*$ under which $S$ is a martingale and $E_R[\varphi]<\infty$. Then

$$
\pi_{P_*}(f)\le \sup_{R\in\mathcal M_{\varphi}(P_*)} E_R[f].
$$

## Depends on

- [Local, generalized and true martingales in discrete time](../one-period-nondominated-arbitrage-and-superhedging/local-and-generalized-martingales-in-discrete-time.md)
- [Probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [A probability with bounded density integrating countably many random variables](../one-period-nondominated-arbitrage-and-superhedging/bounded-density-integrating-countably-many-variables.md)
- [Superhedging bounds expectations under local martingale measures](../one-period-nondominated-arbitrage-and-superhedging/superhedging-bound-under-local-martingale-measures.md)
- [The dual of weighted L¹](dual-of-weighted-l1.md)

## Idea

Bouchard and Nutz invoke Kreps–Yan separation in the weighted space. They give the weight-integrability step: if a nonnegative dual density $Z$ is normalized by $E_{P_*}[Z]=1$, then $Z\varphi$ is essentially bounded and the probability measure $R$ defined by $dR/dP_*=Z$ satisfies $E_R[\varphi]=E_{P_*}[Z\varphi]<\infty$.

## Expansion

The cited proof omits the details of the weighted separation. A full expansion must justify no-arbitrage from the equivalent local martingale measure and the passage to an equivalent reference measure controlling both $\varphi$ and $\sum_{t=0}^T\|S_t\|$, where $\|\cdot\|$ is the Euclidean norm. It must show that the resulting measure makes $S$ a martingale; boundedness of $Z\varphi$ alone does not give integrability of $S_t$ under $R$. The remaining separation steps are closedness of the multi-period superhedgeable cone in the weighted space, Hahn–Banach separation at prices below $\pi_{P_*}(f)$, and the Kreps–Yan argument that combines separating densities to obtain a strictly positive density and hence $R\sim P_*$.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Appendix, proof of Lemma A.3, pp. 856–857, the second inequality in the displayed comparison and the weighted separation argument immediately following it.
