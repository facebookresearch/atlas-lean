# Existence of a coming-down-from-infinity speed for irregular Xi-coalescents

Open problem: decide whether every Ξ-coalescent that comes down from infinity, including those outside the integrability condition of Limic's theorem, has a deterministic speed $v$ with $N(t)/v(t)\to1$ almost surely as $t\to0$; Limic (2010) states that the existence of such a speed in these cases remains open.

**Ξ-coalescents.** Let $\Delta=\{x=(x_1,x_2,\dots):x_1\ge x_2\ge\dots\ge0,\ \sum_ix_i\le1\}$ and let $\Xi$ be a finite measure on $\Delta$ with $\Xi(\{0\})=0$. The Ξ-coalescent started from the partition of $\mathbb N$ into singletons has the merger rates of a coalescent with simultaneous multiple collisions: events $x\in\Delta$ occur at rate $\Xi(dx)/\sum_ix_i^2$, and at an event every block independently receives color $\ell$ with probability $x_\ell$, or no color with probability $1-\sum_\ell x_\ell$, after which the blocks of each color merge. Let $N(t)$ be the number of blocks at time $t$; the coalescent comes down from infinity if $N(t)<\infty$ for all $t>0$ almost surely. Put $\Delta_f=\{x\in\Delta:\sum_{i=1}^nx_i=1\text{ for some finite }n\}$,

$$\psi_\Xi(q)=\int_\Delta\frac{\sum_{i\ge1}\bigl(e^{-qx_i}-1+qx_i\bigr)}{\sum_{i\ge1}x_i^2}\,\Xi(dx),\qquad v_\Xi(t)=\inf\Bigl\{s>0:\int_s^\infty\frac{dq}{\psi_\Xi(q)}<t\Bigr\}.$$

**Known speed.** If $\Xi(\Delta_f)=0$ and

$$\int_\Delta\frac{\bigl(\sum_ix_i\bigr)^2}{\sum_ix_i^2}\,\Xi(dx)<\infty,$$

then $N(t)/v_\Xi(t)\to1$ almost surely as $t\to0$, and $v_\Xi$ is finite if and only if the coalescent comes down from infinity (Limic 2010, Theorem 1).

**Question.** Decide whether, for every finite $\Xi$ on $\Delta$ with $\Xi(\{0\})=0$ and $\Xi(\Delta_f)=0$ whose coalescent comes down from infinity and for which the integral above is infinite, there is a deterministic function $v:(0,\infty)\to(0,\infty)$ with $N(t)/v(t)\to1$ almost surely as $t\to0$.

## What would settle it

- A proof that such a deterministic speed exists for every such $\Xi$, with a formula for $v$ or a characterization of it; or
- an explicit $\Xi$ satisfying the hypotheses for which no deterministic $v$ satisfies $N(t)/v(t)\to1$ almost surely, with proof.

## Status

Status (as of 2026-12-12): Open problem as posed by Limic (2010, §1 and §2.5 of arXiv:0909.1446v2). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

In §1 the source notes that some Ξ-coalescents come down from infinity although their candidate speed $v_\Xi$ is identically infinite, and that some might come down faster than a finite candidate speed, and writes: "The question of whether an asymptotic speed still exists in such cases remains open." In §2.5 it adds that "the existence of a (deterministic) speed, and its relation to the function $t\mapsto2/t$ in these situations, are open problems". For Λ-coalescents no such cases occur: Berestycki, Berestycki and Limic (2010) proved that every Λ-coalescent that comes down from infinity satisfies $N(t)/v_\Lambda(t)\to1$ almost surely. Schweinsberg (2000) introduced Ξ-coalescents and gave a sufficient condition for them to come down from infinity.

## Depends on

- [Merger rates of a coalescent with simultaneous multiple collisions](../../coalescents/xi-coalescents-simultaneous-multiple-collisions.md)

## Proof depends on

None.

## Expansion

A formal statement defines finite measures Ξ on the ranked simplex $\Delta$ with $\Xi(\{0\})=\Xi(\Delta_f)=0$, the Ξ-coalescent on partitions of $\mathbb N$ through its merger rates, the block-counting process $N$, coming down from infinity, and the integrability condition of Limic's theorem. It states the proposition that every such Ξ-coalescent that comes down from infinity and violates the integrability condition admits a deterministic $v$ with $N(t)/v(t)\to1$ almost surely as $t\to0$.

## Sources

- Vlada Limic, "On the speed of coming down from infinity for Ξ-coalescent processes", *Electronic Journal of Probability* 15 (2010), 217–240. <https://doi.org/10.1214/EJP.v15-742>; locators §1, §2.5 and Theorem 1 follow the preprint arXiv:0909.1446v2, <https://arxiv.org/abs/0909.1446v2>
- Julien Berestycki, Nathanaël Berestycki and Vlada Limic, "The Λ-coalescent speed of coming down from infinity", *Annals of Probability* 38 (2010), 207–233. <https://doi.org/10.1214/09-AOP475>
- Jason Schweinsberg, "Coalescents with simultaneous multiple collisions", *Electronic Journal of Probability* 5 (2000), 1–50. <https://doi.org/10.1214/EJP.v5-68>
