# Wave instability needs at least three components

Consider an $n$-component reaction–diffusion system $\partial_t u = D \nabla^2 u + f(u)$ with diagonal diffusion matrix $D = \operatorname{diag}(d_1, \dots, d_n)$, $d_i \ge 0$, and a homogeneous equilibrium $P$ that is stable without diffusion: every complex eigenvalue of the real $n \times n$ matrix $J = J_u f(P)$ has negative real part. A Fourier mode with $|k|^2 = \mu > 0$ evolves under $J - \mu D$. A **wave neutral mode** is a pair $\pm i\omega$, $\omega \ne 0$, of eigenvalues of $J - \mu D$, and a **wave instability** is a nonreal pair of eigenvalues of $J - \mu D$ with positive real part.

**Theorem.**

1. If $n = 2$, then for every such $J$, every $d_1, d_2 \ge 0$ and every $\mu > 0$, every nonreal eigenvalue of $J - \mu D$ has negative real part, so $J - \mu D$ has neither a wave neutral mode nor a wave instability.
2. If $n = 3$ and there are indices $i_1 < i_2$ with $J_{i_1 i_1} + J_{i_2 i_2} > 0$ and $J_{i_1 i_1} J_{i_2 i_2} - J_{i_1 i_2} J_{i_2 i_1} > 0$, then there are diffusion rates with $d_{i_1} = d_{i_2} = 0 < d_{i_3}$, where $i_3$ is the remaining index, and a $\mu^* > 0$ such that $J - \mu^* D$ has a wave neutral mode.
3. Hence $3$ is the least number $n$ of components for which some such $J$, some $d_1, \dots, d_n \ge 0$ and some $\mu > 0$ give a wave neutral mode of $J - \mu D$.

## Remarks

The source's claims beyond the statement above. Villar-Sepúlveda and Champneys state their Proposition 1 as: "Let $P$ be a stable equilibrium point of (1) in the absence of diffusion. Then the minimum number of components that the system needs to develop wave instabilities around $P$ is 3. Furthermore, if $n=3$ and there exist $1\le i_1<i_2\le3$ such that $M_{i_1}+M_{i_2}>0$ and $M_{i_1i_2}>0$, then we can choose diffusion rates $D_1,D_2,D_3\ge0$ such that (1) develops wave instability patterns around $P$" (Section 3). Their proofs reach a wave instability through a purely imaginary pair: "To have a wave instability around $P$, we need to find $\mu>0$ such that the eigenvalues of $J_uf(P)-\mu D$ are pure imaginary" (Section 3, proof of Lemma 8).

## Sources

- E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39. <https://doi.org/10.1007/s00285-023-01870-3> (PMCID: PMC9884266) Section 3, Lemmas 8–11, Proposition 1 and its proof.
