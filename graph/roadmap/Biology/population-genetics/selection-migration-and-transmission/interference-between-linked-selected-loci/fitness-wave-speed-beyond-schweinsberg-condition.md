# Speed of adaptation outside Schweinsberg's condition

Open problem: determine how the mean number of beneficial mutations grows in Schweinsberg's Moran model with beneficial mutations when the mutation rate is so fast that $\log N/[\log(s_N/\mu_N)]^2$ does not tend to $0$, the regime in which Schweinsberg's theorem that the speed converges to the Desai–Fisher prediction does not apply.

**Model.** Fix $N\ge2$, a mutation rate $\mu_N>0$ and a selective advantage $s_N>\mu_N$. A population of exactly $N$ individuals evolves in continuous time. Each individual acquires beneficial mutations at the times of an independent Poisson process of rate $\mu_N$, and offspring inherit all mutations of their parent. At time $0$ no individual carries a mutation. Let $X_j(t)$ be the number of individuals carrying $j$ mutations and $M(t)=N^{-1}\sum_jjX_j(t)$ the mean number of mutations. An individual with $j$ mutations has fitness $\max\{0,1+s_N(j-M(t))\}$. Each individual dies at rate $1$ and is replaced by the offspring of an individual chosen with probability proportional to fitness. Put

$$k_N=\frac{\log N}{\log(s_N/\mu_N)},\qquad a_N=\frac{\log(s_N/\mu_N)}{s_N}.$$

**Known regime.** Let $s_N\to0$. Under the assumptions (A1) $k_N/\log(1/s_N)\to\infty$, (A2) $k_N\log k_N/\log(s_N/\mu_N)\to0$ and (A3) $s_Nk_N\to0$, which imply

$$\lim_{N\to\infty}\frac{\log N}{[\log(s_N/\mu_N)]^2}=0,\tag{1.7}$$

Schweinsberg proved that $M(a_Nt)/k_N$ converges in probability, uniformly on compact subsets of $[0,1)\cup(1,\infty)$, to an explicit function $m(t)$ with $m(t)/t\to2$. So the population acquires mutations at the long-run rate $2s_N\log N/[\log(s_N/\mu_N)]^2$, as Desai and Fisher predicted, when first $N\to\infty$ at fixed rescaled time $t$ and then $t\to\infty$.

**Question.** For parameter sequences with $\mu_N<s_N$ for which (1.7) fails, determine the asymptotic behavior of $M(t)$ as $N\to\infty$, in particular its long-run rate of increase.

## What would settle it

- For parameter sequences for which (1.7) fails, explicit scales $\tilde a_N$, $\tilde k_N$ and a deterministic function $\tilde m$ with $M(\tilde a_Nt)/\tilde k_N\to\tilde m(t)$ in probability, together with the long-run rate of increase of $M$, with proof.
- A partial answer treats a stated subregime, such as $\log N/[\log(s_N/\mu_N)]^2\to c\in(0,\infty)$.

## Status

Status (as of 2026-12-12): Open problem as posed by Schweinsberg (2017, §2.3 of arXiv:1507.00393v1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

In §2.3 the source conjectures that its main results remain true when (A2) is replaced by (1.7), and leaves open how the process evolves when the mutation rates are so fast that (1.7) fails. Desai and Fisher (2007) derived the speed $2s_N\log(Ns_N)/[\log(s_N/\mu_N)]^2$ heuristically, and Schweinsberg (2017) proved the results above (Theorems 1.1 and 1.2) for $s_N\to0$ under (A1)-(A3). Without $s_N\to0$ the three assumptions allow $k_N\to0$ and, with probability tending to one, no mutation at all up to the time $a_Nt$, for example $s_N=\exp(-(\log N)^{-2})$ and $\mu_N=s_N\exp(-(\log N)^2)$; there $M(a_Nt)/k_N$ tends to $0$ in probability.

## Depends on

None.

## Proof depends on

None.

## Expansion

A complete expansion splits the regime in which (1.7) fails into subregimes by the limit of $\log N/[\log(s_N/\mu_N)]^2$ when it exists (a positive constant or infinity), by subsequential limits including zero when the ratio oscillates and by whether $s_N\to0$, (A1) and (A3) continue to hold, and gives each subregime a page stating a limit theorem for $M(\tilde a_Nt)/\tilde k_N$ with explicit scales and limit, together with a page for the long-run rate of increase of $M$.

## Sources

- Michael M. Desai and Daniel S. Fisher, "Beneficial mutation–selection balance and the effect of linkage on positive selection", *Genetics* 176 (2007), 1759–1798. <https://doi.org/10.1534/genetics.106.067678>
- Jason Schweinsberg, "Rigorous results for a population model with selection I: evolution of the fitness distribution", *Electronic Journal of Probability* 22 (2017), paper 37, 1–94. <https://doi.org/10.1214/17-EJP57>; locators §1 (Theorems 1.1 and 1.2, condition (1.7)) and §2.3 follow the preprint arXiv:1507.00393v1, <https://arxiv.org/abs/1507.00393v1>
