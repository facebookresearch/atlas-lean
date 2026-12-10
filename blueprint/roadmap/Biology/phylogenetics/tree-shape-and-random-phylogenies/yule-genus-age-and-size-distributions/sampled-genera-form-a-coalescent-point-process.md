# Sampled genera form a coalescent point process

This page concerns genera whose species diversify by a general Markov process that may include species extinction, and of which only a random sample is observed at the present time. It asks how the coalescence times, ages and sizes of the sampled genera are jointly distributed.

**Setting.** Within each genus, the number of species $Z = (Z_t)$, with $Z_0 = 1$ at the founding of the genus, is a time-homogeneous, integer-valued Markov process for which $0$ is absorbing, so a genus with no species is extinct. The lifetime $L$ of a genus is the extinction time of $Z$, $L = \inf\{t > 0 : Z_t = 0\}$, with $L = \infty$ when $Z$ never hits $0$. Each extant genus founds daughter genera (generic births), one at a time, at rate $g$, independently of its diversification, and a daughter genus starts with one species. The process starts with one genus at time $0$ and is observed at time $T$, when each extant genus is sampled independently with probability $f$, and the sample is conditioned to be nonempty. Let $N$ be the number of sampled genera, numbered $0, 1, \dots, N - 1$ in the order of the genus phylogeny. For $1 \le i \le N - 1$, $A_i$ is the age of the $i$-th sampled genus (the time since its founding), $S_i$ is its size (its number of species), and $H_i$ is its coalescence time with sampled genus $i - 1$ (the time back from $T$ to their most recent common ancestor). The first sampled genus, numbered $0$, has no triple. The sequence of triples is killed at the first $H_i > T$: it consists of the terms of an i.i.d. sequence that come before the first term whose first component is larger than $T$, so it has $N - 1$ terms.

Let $v$ be the density of $L$ (of total mass $\mathbb P(L < \infty)$), let $\psi(x) = x - g + g\,\mathbb E[e^{-xL}] = x - g + g\int_0^\infty e^{-xt}v(t)\,dt$ for $x > 0$, and let $\eta$ be the Malthusian parameter: the only positive root of $\psi$ when $g\mathbb E[L] > 1$, in which case $\eta \in (0, g]$, with $\eta = g$ exactly when $L = \infty$ almost surely, as in Yule's model, and $\eta = 0$ in the critical case $g\mathbb E[L] = 1$. Let $W$ be the unique increasing solution with $W(0) = 1$ of $W'(t) = g\big(W(t) - \int_0^t W(s)v(t-s)\,ds\big)$, and let $W_f = 1 - f + fW$.

**Theorem.** If within-genus diversification $Z$ (with $Z_0 = 1$) is any time-homogeneous, integer-valued Markov process for which $0$ is absorbing, genera have a lifetime $L$ (the extinction time of $Z$, possibly infinite), generic births occur at rate $g$ with $g\mathbb E[L] \ge 1$, and extant genera are sampled independently with probability $f$, the sample being conditioned to be nonempty, then the coalescence times, ages and sizes $(H_i, A_i, S_i)$ of the sampled genera form an i.i.d. sequence distributed as a triple $(H, A, S)$ and killed at the first $H_i > T$ (a coalescent point process). Moreover, $H$ and $S$ are independent conditionally on $A$, and

$$\mathbb P(A \in da) = g e^{-\eta a}\,\mathbb P(L > a)\,da, \qquad \mathbb P(H < h,\ A \in da) = \frac{f\,W(h - a)}{W_f(h)}\,g\,\mathbb P(L > a)\,da \quad (0 < a \le h),$$

$$\mathbb P(H = A \in da) = \frac{f}{W_f(a)}\,g\,\mathbb P(L > a)\,da, \qquad \mathbb P(S = k \mid A = a) = \mathbb P(Z_a = k \mid Z_a \ne 0), \qquad \mathbb P(S = k,\ A \in da) = g\,\mathbb P(Z_a = k)\,e^{-\eta a}\,da .$$

## Proof sketch

With extinction, the reconstructed tree of sampled genera is a coalescent point process with i.i.d. node depths $H_i$, which carries the independence of ages and sizes to the general case.

## Sources

- Amaury Lambert, "Ages, sizes and (trees within) trees of taxa and of urns, from Yule to today", *Philosophical Transactions of the Royal Society B: Biological Sciences* 380 (2025), 20230305, <https://doi.org/10.1098/rstb.2023.0305>. Preprint version: arXiv:2409.14536 (2024), Theorem 3.2 (Section 3), <https://doi.org/10.48550/arXiv.2409.14536>.
