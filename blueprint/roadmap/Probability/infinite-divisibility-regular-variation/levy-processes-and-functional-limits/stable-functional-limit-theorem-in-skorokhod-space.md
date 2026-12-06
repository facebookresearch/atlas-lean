# Functional limit theorem in $D([0,1])$ for domains of attraction of stable laws

If i.i.d. real random variables $(\xi_k)_{k \ge 1}$ lie in the domain of attraction of a nondegenerate $\alpha$-stable law ($\alpha \in (0, 2)$), then the rescaled partial-sum step processes converge weakly in Skorokhod space $D([0, 1])$ to an $\alpha$-stable Lévy process.

Let $(\xi_k)_{k \ge 1}$ be i.i.d. real random variables belonging to the domain of attraction of a nondegenerate $\alpha$-stable law $\mu$ with $\alpha \in (0, 2)$, so that there exist constants $a_n > 0$ (regularly varying of index $1/\alpha$) and $b_n \in \mathbb{R}$ with $a_n^{-1}(\sum_{k=1}^n \xi_k - b_n) \xrightarrow{d} \mu$. Define the càdlàg partial-sum process in $D([0, 1], \mathbb{R})$ by

$$
X_t^{(n)} := a_n^{-1}\left(\sum_{k=1}^{\lfloor nt \rfloor} \xi_k - t\, b_n\right), \qquad t \in [0, 1].
$$

Then $X^{(n)} \xrightarrow{d} X$ in the Skorokhod $J_1$-topology on $D([0, 1], \mathbb{R})$, where $X = (X_t)_{t \in [0, 1]}$ is the $\alpha$-stable Lévy process with $X_1 \sim \mu$. Unlike Donsker's invariance principle ($\alpha = 2$), the limit has jumps and the convergence cannot hold in the uniform topology.

## Depends on

- [Domain of attraction](../stable-distributions-and-domains-of-attraction/in-domain-of-attraction.md)
- [Skorokhod space D[0,T] with J1 metric](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-with-j1-metric.md)
- [$\alpha$-stable Lévy processes and self-similarity](alpha-stable-levy-processes-and-scaling.md)
- [Weak convergence in $C([0,1])$ and $D([0,1])$ via Prokhorov tightness](prokhorov-tightness-bridge-c-and-d.md)

## Proof depends on

- [Domain of attraction](../stable-distributions-and-domains-of-attraction/in-domain-of-attraction.md)
- [Aldous tightness criterion in D([0,T],E) with initial and compact-containment conditions](../../convergence-of-measures/skorokhod-space/aldous-tightness-criterion-in-d-0-t-e-with-initi.md)
- [$\alpha$-stable Lévy processes and self-similarity](alpha-stable-levy-processes-and-scaling.md)
- [Weak convergence in $C([0,1])$ and $D([0,1])$ via Prokhorov tightness](prokhorov-tightness-bridge-c-and-d.md)

## Expansion

Break the Skorokhod functional limit theorem into three components:
1. **Finite-dimensional convergence:** use independent stationary increments and regular variation of $a_n$ to show $X_t^{(n)} - X_s^{(n)} \xrightarrow{d} X_{t-s}$ and joint convergence of disjoint increments.
2. **$J_1$-tightness via Aldous's criterion:** apply stopping-time increment bounds (or Jacod–Shiryaev's Lévy-characteristic convergence criteria) to establish tightness of $\{X^{(n)}\}$ in $(D([0, 1]), J_1)$.
3. **Identification of the limit:** combine tightness with the weak-convergence bridge on $D([0, 1])$.

## Sources

- J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed., Grundlehren der mathematischen Wissenschaften 288, Springer (2003), [Springer](https://link.springer.com/book/10.1007/978-3-662-05265-5), Chapter VII, Section 3, Theorem 3.4 and Corollary 3.6.
- A. V. Skorokhod, *Limit theorems for stochastic processes with independent increments*, Theory Probab. Appl. 2 (1957), 138–171, [DOI](https://doi.org/10.1137/1102011).
