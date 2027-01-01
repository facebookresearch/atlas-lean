# Partial coalition strategies and their successors

Let $G$ be an iCGS with players $I$ and actions $D$, let $A\subseteq I$ be a coalition and let $Q\subseteq H_G$ be a set of histories. Write $\operatorname{PStr}^G_A(Q)$ for the set of tuples $\sigma=(\sigma_i)_{i\in A}$ of functions $\sigma_i:Q\to D$ satisfying, for every $i\in A$ and $h,k\in Q$,

$$
\sigma_i(h)\in d(i,\operatorname{last}(h)),\qquad
h\sim_i k\ \Longrightarrow\ \sigma_i(h)=\sigma_i(k).
$$

Each component has domain exactly $Q$. Taking $Q=H_G$ gives total strategies. For $Q=\varnothing$ each component is the empty function; for $A=\varnothing$ the tuple is empty.

For $\sigma\in\operatorname{PStr}^G_A(Q)$ and $h\in Q$, the successor set $\operatorname{succ}_G(h,\sigma)$ consists of all histories $h a t$ extending $h$ by one transition $(\operatorname{last}(h),a,t)\in T$ with $a_i=\sigma_i(h)$ for every $i\in A$.

## Depends on

- [Concurrent games with imperfect information and protocols](imperfect-information-concurrent-games.md)
- [Common knowledge on histories with perfect recall](common-knowledge-of-histories.md)

## Proof depends on

None.

## Sources

- F. Belardinelli, C. Dima, V. Malvone and F. Tiplea, *A Hennessy-Milner Theorem for ATL with Imperfect Information*, Proceedings of the 35th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2020), pp. 181–194, [doi:10.1145/3373718.3394784](https://doi.org/10.1145/3373718.3394784) (not read; unverified).
- Locators from [arXiv:2006.15000v1](https://arxiv.org/pdf/2006.15000v1) (2020), which was read: §2, Definition 3 (total strategies), PDF p. 5; §3, partial strategies and successors before Definition 5, PDF pp. 7–8.
