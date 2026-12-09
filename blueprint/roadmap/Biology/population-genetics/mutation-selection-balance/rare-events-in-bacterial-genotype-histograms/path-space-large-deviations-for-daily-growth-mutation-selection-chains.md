# Path-space large deviations for daily growth–mutation–selection chains

**Model.** A bacterial population of fixed size $N$ carries $g \ge 2$ genotypes, with histogram $H_t \in \mathcal H = \{H \in [0,1]^g : \sum_j H(j) = 1\}$ at the start of day $t$. Each day:

1. **growth:** genotype $j$ multiplies by a fixed factor $F_j > 1$ ($F_1 < \dots < F_g$), so the histogram becomes $\Phi(H)$, $\Phi_j(H) = F_jH(j)/\langle F, H\rangle$;
2. **mutation:** independent Poisson counts $R_{jk}$ have means $mNF_jH(j)q_{jk}$ before conditioning on $\sum_k R_{jk} \le NF_jH(j)$ for every $j$, where $0 < m \le 10^{-6}$, $q_{jk} \ge 0$, $\sum_k q_{jk}=1$ and $q_{jj}=0$;
3. **selection:** $N$ cells are sampled independently from the post-mutation histogram to form the next day's population.

For normalized mutation counts $r=R/N$, the post-mutation histogram is
$$
\Psi_j(H,r)=\frac{F_jH(j)-\sum_k r_{jk}+\sum_k r_{kj}}{\langle F,H\rangle}.
$$
The conditioned mutation law is obtained by normalizing the product of the Poisson masses on the feasible count matrices. Selection has the multinomial histogram law obtained from $N$ independent genotype draws.

This defines a Markov chain on $N$-rational histograms with one-step conditional mean $f_N(H) = \mathbb E[H_{t+1} \mid H_t = H]$. For every interior $H$, $f_N(H)\to f(H)$ as $N\to\infty$, where
$$
f_j(H)=\frac{F_jH(j)-m\sum_k F_jH(j)q_{jk}+m\sum_k F_kH(k)q_{kj}}{\langle F,H\rangle}.
$$
The **mean trajectory** here is the deterministic limiting trajectory $\bar H_{t+1}=f(\bar H_t)$.

**One-step cost.** For interior histograms $H,G$, define the one-step cost by
$$
C_m(H,G)=\inf_r\left\{
\sum_{j,k}\left[r_{jk}\log\frac{r_{jk}}{mF_jH(j)q_{jk}}-r_{jk}+mF_jH(j)q_{jk}\right]
+\mathrm{KL}(G\|\Psi(H,r))
\right\},
$$
where $r_{jk}\ge0$, $r_{jj}=0$, $\sum_k r_{jk}\le F_jH(j)$, $r_{jk}=0$ whenever $q_{jk}=0$, and every coordinate of $\Psi(H,r)$ is positive. Zero summands use the continuous convention $0\log0=0$. At $m=0$, set $C_0(H,G)=\mathrm{KL}(G\|\Phi(H))$. A histogram $H$ represents the probability measure $\sum_j H(j)\delta_j$ in the Kullback–Leibler divergence.

For $0<m\le10^{-6}$, $C_m(H,G)\ge0$, vanishing only at $G=f(H)$. The one-step conditional probability of a closed radius-$1/N$ tube from $H$ to $G$ is log-equivalent to $e^{-NC_m(H,G)}$ along admissible population sizes.

For every $a>0$, there is $\delta>0$ such that $C_m(H,G)$ is jointly smooth in $(m,H,G)$ on $0\le m<\delta$ and interior histograms whose coordinates all exceed $a$. For each fixed pair of interior histograms, as $m\to0+$,
$$
C_m(H,G) = \mathrm{KL}\big(G \,\|\, \Phi(H)\big) + m\sum_{j,k}F_jH(j)q_{jk}\Big[1 - \frac{U_k}{U_j}\Big] + O(m^2), \qquad U_j = \exp\Big(\frac{G_j}{F_jH(j)}\Big).
$$
The remainder is $O(m^2)$ for that fixed pair $H,G$.

**Theorem (large deviations on tubes of paths).** For paths $\mathbf h = (H_1,\dots,H_T)$ with $T=L+1\ge1$, set $\lambda(\mathbf h) = \sum_{t=1}^{T-1}C_m(H_t, H_{t+1})$ and $\Lambda(A) = \inf_{\mathbf h \in A}\lambda(\mathbf h)$. A closed tube $\mathcal T(\mathbf h,\epsilon)$ consists of histogram paths with the same initial histogram $H_1$ and coordinate sup-distance at most $\epsilon$ from $\mathbf h$.

Let $N_n$ be positive integers tending to infinity such that $H_1$ is $N_n$-rational for every $n$. For every interior path $\mathbf h$ and every $\epsilon>0$ such that its tube consists entirely of interior paths, the random histogram path started at $H_1$ satisfies
$$
\frac1{N_n}\log P_{N_n}(\hat{\mathbf h} \in \mathcal T) \to -\Lambda(\mathcal T) \quad (n \to \infty),
$$
with natural logarithms and $\log0=-\infty$. Thin tubes $\mathcal T(\mathbf h,1/N_n)$ have probability log-equivalent to $e^{-N_n\lambda(\mathbf h)}$.

Consequently the mean trajectory is an interior zero-cost path and is the unique zero-cost path with its initial histogram. The **most likely path** from $H$ to a rare target $G$ (e.g. emergence of a non-dominant genotype), and more generally to any interior target $G$, in $T$ observations minimizes $\lambda$ over interior paths with these endpoints. Precisely, an interior path $\mathbf h$ is most likely at exponential scale if, for every competing interior path $\mathbf p$ with the same endpoints and every $\eta>0$, eventually
$$
e^{-N_n\eta}P_{N_n}\big(\mathcal T(\mathbf p,1/N_n)\big)
\le P_{N_n}\big(\mathcal T(\mathbf h,1/N_n)\big).
$$
This condition is equivalent to $\lambda(\mathbf h)\le\lambda(\mathbf p)$ for every such competing path.

## Expansion

Without mutation, one day is multinomial sampling from $\Phi(H)$, whose Cramér rate is exactly the relative entropy $\mathrm{KL}(G\|\Phi(H))$ (Sanov's theorem); rare Poisson mutations add the $O(m)$ correction. Markov additivity turns one-step costs into the path functional $\lambda$. The minimization over paths is a discrete optimal-control problem; it can be solved by reverse-time geodesic shooting with gradients of $C$, which scales to many genotypes.

Proof prerequisites:

- [Sanov's theorem for finite alphabets](../../../../InformationTheory/entropy-and-mutual-information/method-of-types/sanov-theorem-for-finite-alphabets.md)

## Sources

- Yingxue Su, Brett Geiger, Ilya Timofeyev, Andreas Mang and Robert Azencott, "Rare events analysis and computation for stochastic evolution of bacterial populations", *Stochastic Analysis and Applications* 43 (2025), 1–29, <https://doi.org/10.1080/07362994.2024.2422913>. Numbering as in the preprint arXiv:2308.14135v1, <https://arxiv.org/abs/2308.14135v1>: Section 2 (model), Section 3 (cost expansion and Theorem 3.1), Sections 4–5 (geodesic shooting).
