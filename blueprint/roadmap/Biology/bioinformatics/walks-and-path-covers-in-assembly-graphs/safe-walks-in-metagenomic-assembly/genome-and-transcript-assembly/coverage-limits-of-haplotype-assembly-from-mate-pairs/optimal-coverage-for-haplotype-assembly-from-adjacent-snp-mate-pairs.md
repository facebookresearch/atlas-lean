# Optimal coverage for haplotype assembly from adjacent-SNP mate-pairs

**Model.** A diploid chromosome carries $n$ SNPs, all heterozygous: one homologue has alleles $S_1,\dots,S_n\in\{0,1\}$ and the other $S_1^c,\dots,S_n^c$. The haplotype is determined up to swapping homologues by the parities $L_i=S_i\oplus S_{i+1}$, $1\le i\le n-1$. Each aligned mate-pair read covers SNPs $i,i+1$ with $i$ uniform in $\{1,\dots,n-1\}$, comes from either homologue with probability $\tfrac12$, and each of its two SNP calls is wrong independently with probability $p$. $c(p)$ is the *optimal coverage* if for every $\epsilon$ with $0<\epsilon<1$, $(c(p)-\epsilon)n\ln n$ reads do not suffice to reconstruct with probability at least $1-\epsilon$, while $(c(p)+\epsilon)n\ln n$ reads do, as $n\to\infty$.

**Theorem.** Let $\theta=2p(1-p)$ be the probability that a read reports the wrong parity and $D(\theta)=D(\tfrac12\,\|\,\theta)$ the relative entropy in nats. Then, for $p\ne\tfrac12$,

$$c(p)=\frac1{1-e^{-D(\theta)}}$$

is the optimal coverage. In the noiseless case $p=0$, reconstruction is the coupon collector problem on $n-1$ adjacent pairs, so $c(n-1)\log(n-1)$ reads succeed with high probability for $c>1$ and fail for $c<1$.

## Remarks

The source defines $c(p)$ as the optimal coverage "for any $\epsilon > 0$" (Section III, p. 3); this fails, see the Expansion. The source proves its theorem in a relaxation of this model: "We will not fix the number of reads $M$ to be $c(p)(n-1) \ln n$ but instead allow $M$ to be random, and in particular, be distributed as Poiss$(c(p)(n-1) \ln n)$", a relaxation that, it states, "only simplifies the analysis and does not affect the result" (Section III, p. 3). Its Theorem 3.1 states no condition on $p$; its proof assumes $\theta<\tfrac12$ (Section III, p. 4, before (5)), that is $p\ne\tfrac12$.

## Expansion

In the source's Poisson relaxation (see Remarks), the observed parities of pair $i$ are $N_i\sim\mathrm{Poisson}(c\ln n)$ independent copies of $L_i$ sent through a binary symmetric channel with crossover $\theta$, a repetition code, and the ML rule is a majority vote. Chernoff and method-of-types bounds give $\frac{1}{2(N_i+1)^2}e^{-N_iD(\theta)}\le\mathbb P(\text{wrong }L_i\mid N_i)\le e^{-N_iD(\theta)}$, and averaging over the Poisson $N_i$ gives $\mathbb P(\text{wrong }L_i)\approx n^{-c(1-e^{-D(\theta)})}$. A union bound over the $n-1$ pairs succeeds when $c(1-e^{-D(\theta)})>1$, and independence of the pairs under Poisson splitting makes some pair fail with high probability when $c(1-e^{-D(\theta)})<1$.

Derived here, not stated in the source: for $\epsilon \ge 1$ the requirement of reconstructing with probability at least $1 - \epsilon \le 0$ is met by every assembler, so the clause that $(c(p) - \epsilon)n\ln n$ reads do not suffice fails for every $c(p)$; for instance, at $p = 0$, where $c(0) = 1$, the definition with $\epsilon = 1$ would require $0$ reads not to reconstruct with probability at least $0$. For $\epsilon > c(p)$ the read count $(c(p) - \epsilon)n\ln n$ is negative, while for $0 < \epsilon < 1$ it is positive, since $c(p) \ge 1$. At $p = \tfrac12$ no finite coverage suffices: then $\theta = \tfrac12$ and $D(\theta) = D(\tfrac12\,\|\,\tfrac12) = 0$, so every read reports the right parity with probability $\tfrac12$, independently of the haplotype, and the reads carry no information about it. At $p = 0$ and at $p = 1$, $\theta = 0$ and $D(\tfrac12\,\|\,0) = \infty$, so the formula gives $c(0) = c(1) = 1$, the coverage of the noiseless case. At $p = 1$ both calls of every read are wrong, so every read reports the right parity, as at $p = 0$; reconstruction then succeeds exactly when every adjacent pair is covered.

## Sources

- G. M. Kamath, E. Şaşoğlu, D. Tse, "Optimal haplotype assembly from high-throughput mate-pair reads", in *2015 IEEE International Symposium on Information Theory (ISIT)*, pp. 914–918, <https://doi.org/10.1109/ISIT.2015.7282588>; numbering, page numbers and quotations as in arXiv:1502.01975 (v1), the version read, <https://doi.org/10.48550/arXiv.1502.01975>. Section II (noiseless coupon-collector case) and Section III (definition of optimal coverage, p. 3; Eqs. (1)–(9); Theorem 3.1 with its proof).
