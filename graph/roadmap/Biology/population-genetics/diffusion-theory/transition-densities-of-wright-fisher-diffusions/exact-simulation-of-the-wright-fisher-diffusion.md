# Exact simulation of the Wright–Fisher diffusion

This node covers exact simulation of Wright–Fisher diffusions. Jenkins and Spanò (2017) show that it is
possible to simulate exactly from a broad class of Wright–Fisher diffusions and their bridges: for
reversible neutral diffusions they exploit an eigenfunction expansion of the transition function, which
applies also to the Fleming–Viot process, and for more general drifts, including selection, they develop
an exact rejection algorithm using retrospective simulation. In the neutral case the transition law is a
mixture, over the number of non-mutant ancestral lineages, of binomial-then-Beta draws.

## Depends on

None among the pages.

## Proof depends on

- [Beta-mixture marginals for every mutation Wright-Fisher solution](line-of-descent-mixture-representation-of-the-tr.md)
- [Finite and entrance transition probabilities for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)
- [Alternating-series bounds for the line-of-descent probabilities](alternating-series-bounds-for-q-n-t.md)

## Expansion

A sound expansion states the line-of-descent mixture representation of the neutral transition law, the
sampling of the number of lineages from its series representation, and then the correctness and almost
sure termination of the neutral algorithm; the rejection algorithm for general drifts is a separate page.

- Prove that for $\theta_1,\theta_2>0$ and $t>0$ the law of $X_t$ for the neutral Wright–Fisher diffusion started at $x$ is $\sum_{m\ge0}q^\theta_m(t)\sum_{l=0}^m\binom ml x^l(1-x)^{m-l}\operatorname{Beta}(\theta_1+l,\theta_2+m-l)$ ([Beta-mixture marginals for every mutation Wright-Fisher solution](line-of-descent-mixture-representation-of-the-tr.md)).
- Prove that drawing $m$ with probabilities $q^\theta_m(t)$, then $L\sim\operatorname{Binomial}(m,x)$, then $Y\sim\operatorname{Beta}(\theta_1+L,\theta_2+m-L)$ returns a draw from that law (used without proof in Jenkins and Spanò, 2023, arXiv:1506.06998v4, Section 2.1, Algorithm 1, citing R. C. Griffiths and W. H. Li, *Simulating allele frequencies in a population and the genetic differentiation of populations under mutation pressure*, 1983).
- Prove that for $t>0$ the entrance probabilities of the line count are $q^\theta_m(t)=\sum_{k\ge m}(-1)^{k-m}a^\theta_{km}e^{-k(k+\theta-1)t/2}$ for $m\ge1$ and $q^\theta_0(t)=1+\sum_{k\ge1}(-1)^ka^\theta_{k0}e^{-k(k+\theta-1)t/2}$, where $a^\theta_{km}=(\theta+2k-1)(\theta+m)_{(k-1)}/(m!\,(k-m)!)$ for $k\ge1$ and $u_{(n)}=u(u+1)\cdots(u+n-1)$, $u_{(0)}=1$ ([Finite and entrance transition probabilities for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)).
- Prove that, with $b_k(m)=a^\theta_{km}e^{-k(k+\theta-1)t/2}$ (and $b_0(0)=1$), $C_m=\inf\{i\ge0:b_{m+i+1}(m)<b_{m+i}(m)\}$ and $D_0=\inf\{k\ge(\frac1t-\frac{\theta+1}2)\vee0:(\theta+2k+1)e^{-(2k+\theta)t/2}<1\}$, one has $C_m<\infty$ for every $m$, $b_k(m)$ decreases to $0$ for $k\ge m+C_m$, and $C_m=0$ for every $m>D_0$ ([Alternating-series bounds for the line-of-descent probabilities](alternating-series-bounds-for-q-n-t.md)).
- Prove that for a law on $\mathbb N$ with $p_m=\sum_{k\ge0}(-1)^kb_k(m)$ and $b_k(m)\downarrow0$ in $k$ for each $m$, the alternating series method returns an exact draw after finitely many terms (used without proof in Jenkins and Spanò, 2023, arXiv:1506.06998v4, Section 2.2, citing Devroye, *Non-uniform random variate generation*, 1986, Chapter 4).
- Prove that Algorithm 2 halts almost surely and returns a draw with probabilities $(q^\theta_m(t))_{m\ge0}$ (Jenkins and Spanò, 2023, arXiv:1506.06998v4, Section 2.2, Algorithm 2).

## Sources

- P. A. Jenkins and D. Spanò, "Exact simulation of the Wright–Fisher diffusion", Annals of Applied
  Probability 27 (2017), 1478–1509, <https://doi.org/10.1214/16-AAP1236>.
- O. Papaspiliopoulos, M. Ruggiero and D. Spanò, "Conjugacy properties of time-evolving Dirichlet and gamma random measures", Electronic Journal of Statistics 10 (2016), 3452–3489, <https://doi.org/10.1214/16-EJS1194>, preprint <https://arxiv.org/abs/1607.02896>, Section 2.1.2, equation (11) (the mixture representation of the Wright–Fisher transition function).
- P. A. Jenkins and D. Spanò, arXiv:1506.06998v4 (2023), read; published as Ann. Appl. Probab. 27 (2017), 1478–1509.
