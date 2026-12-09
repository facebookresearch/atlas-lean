# Limit of binned posteriors for Poisson snapshots

This page considers Bayesian inference of the rates behind a snapshot of particle positions when the positions are reported only as counts in spatial bins. It asks what the binned posteriors become as the bins are refined without limit, and how they relate to the likelihood of the exact positions.

Let $\Omega \subset \mathbb{R}^d$ be an open domain with compact closure. Let a snapshot $\vec x = \{x_1, \dots, x_n\}$ be a Poisson point process on $\Omega$ with intensity $u(x;\theta) \ge 0$. This means that for disjoint Borel sets $A_1, \dots, A_K \subset \Omega$, the numbers $N(A_k)$ of points in $A_k$ are independent and $N(A_k) \sim \mathrm{Pois}\big(\int_{A_k} u(x;\theta)\,dx\big)$. Here $u$ is the birth–diffusion–death intensity, and $\theta = (\lambda, \mu)$ lies in the parameter space $\Theta = \mathbb{R}_+ \times \mathbb{R}_+$. The parameters $\lambda = \kappa_+ L_0^2/D$ and $\mu = \kappa_- L_0^2/D$ are the nondimensional birth and death rates. In these formulas, $\kappa_+$ is the rate at which particles are born, $\kappa_-$ is the rate at which they switch state (die), $D$ is their diffusivity and $L_0$ is a typical cell size. The point-process likelihood is

$$ L(\theta;\vec x) = \Big(\prod_{i=1}^{n} u(x_i;\theta)\Big)\, \exp\Big(-\int_\Omega u(x;\theta)\, dx\Big) . $$

A partition of $\Omega$ is a finite family of mutually disjoint Borel sets, each of positive volume, whose union is $\Omega$. A sequence of partitions $\mathcal{A}_K = (A_{1,K}, \dots, A_{K,K})$ is nested if, whenever $K_1 < K_2$, every set of $\mathcal{A}_{K_2}$ is contained in some set of $\mathcal{A}_{K_1}$. The mesh of $\mathcal{A}_K$ is $\max_k |A_{k,K}|$, where $|A|$ denotes the volume of $A$. Write $n_{k,K}(\vec x)$ for the bin counts, the number of points of $\vec x$ in $A_{k,K}$, and let $\pi$ be a prior on $\Theta$, a probability density with respect to Lebesgue measure. The posterior given only the bin counts is

$$ \pi_K(\theta \mid \vec x) = \frac{P_\theta\big(N(A_{1,K}) = n_{1,K}(\vec x), \dots, N(A_{K,K}) = n_{K,K}(\vec x)\big)\,\pi(\theta)}{\int_\Theta P_\vartheta\big(N(A_{1,K}) = n_{1,K}(\vec x), \dots, N(A_{K,K}) = n_{K,K}(\vec x)\big)\,\pi(\vartheta)\,d\vartheta} , $$

where $P_\theta$ is probability under the parameter $\theta$ and $\vartheta$ is the variable of integration over $\Theta$.

**Standing assumptions.** The points $x_1, \dots, x_n$ of the snapshot are distinct, and for each $\theta \in \Theta$ the intensity $u(\cdot;\theta)$ is continuous at each $x_i$. For each $i$, write $A_{k_i,K}$ for the bin of $\mathcal{A}_K$ that contains $x_i$; there are radii $r_K \to 0$ such that $A_{k_i,K}$ lies in the ball $B(x_i, r_K)$ of radius $r_K$ about $x_i$ for every $i$ and $K$ (nested dyadic cubes are an example). There is a function $U \colon \Theta \to \mathbb{R}_+$ with $u(x;\theta) \le U(\theta)$ for all $x \in \Omega$ and $\int_\Theta U(\vartheta)^n \pi(\vartheta)\,d\vartheta < \infty$, and $0 < \int_\Theta L(\vartheta;\vec x)\pi(\vartheta)\,d\vartheta < \infty$. The source states the proposition without these conditions. Nestedness and a vanishing mesh alone do not make the bins containing $x_i$ shrink to $x_i$ (nested thin strips are a counterexample), and the limit needs that shrinking.

**Proposition.** Under the standing assumptions above, if $\mathcal{A}_K$ is a nested sequence of partitions of $\Omega$ whose mesh tends to zero, and $\pi_K(\theta\mid\vec x)$ is the posterior under prior $\pi$ given only the bin counts, then $\pi_K(\theta \mid \vec x) \to L(\theta;\vec x)\pi(\theta)/\int_\Theta L(\vartheta;\vec x)\pi(\vartheta)\,d\vartheta$ for every $\theta \in \Theta$.

## Depends on

- [Poisson snapshot theorem for birth–diffusion–death particles](poisson-snapshot-theorem-for-birth-diffusion-death-particles.md)

## Proof depends on

- [Poisson snapshot theorem for birth–diffusion–death particles](poisson-snapshot-theorem-for-birth-diffusion-death-particles.md)

## Expansion

Once the partition is fine enough that each bin holds at most one particle, the binned probability equals $e^{-\int_\Omega u}\prod_i \int_{A_{k_i}} u$. Dividing by the bin volumes and applying the Lebesgue differentiation theorem gives $L(\theta;\vec x)$, and the volume factors cancel in the posterior.

## Sources

- Christopher E. Miles, Scott A. McKinley, Fangyuan Ding, Richard B. Lehoucq, "Inferring Stochastic Rates from Heterogeneous Snapshots of Particle Positions", Bulletin of Mathematical Biology 86 (2024), 74, <https://doi.org/10.1007/s11538-024-01301-4>. Published version of arXiv:2311.04880, cited next; locators there refer to the arXiv version.
- C. E. Miles, S. A. McKinley, F. Ding, R. B. Lehoucq, "Inferring stochastic rates from heterogeneous snapshots of particle positions", arXiv:2311.04880 (2023), Section 4.3 (Proposition 4.1). <https://doi.org/10.48550/arXiv.2311.04880>
