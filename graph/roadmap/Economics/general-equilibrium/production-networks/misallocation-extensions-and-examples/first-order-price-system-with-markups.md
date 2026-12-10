# First-order price system with markups

In a [production network with markups](../productivity-and-misallocation/production-network-with-markups.md), split indices into goods $G = \{1, \dots, N\}$ and factors $F$, and write the cost-based input-output matrix in blocks $\tilde\Omega_{GG}$ and $\tilde\Omega_{GF}$; its factor rows are zero. Suppose each unit cost function $C_i$ is differentiable, so that $\tilde\Omega_{ij} = \partial \log C_i/\partial \log p_j$ at the equilibrium. Suppose $I - \tilde\Omega$ is invertible; by the first claim of the theorem, this is equivalent to the invertibility of $I - \tilde\Omega_{GG}$. Suppose goods prices $p_G$ are differentiable functions of $(\log A, \log \mu, \log w)$ that satisfy the pricing rule $p_i = \mu_i C_i(p, w)/A_i$ identically.

**Theorem.** Then $I - \tilde\Omega_{GG}$ is invertible, its inverse is the goods block $\tilde\Psi_{GG}$ of $\tilde\Psi = (I - \tilde\Omega)^{-1}$, the goods-factor block of $\tilde\Psi$ is $\tilde\Psi_{GF} = \tilde\Psi_{GG}\tilde\Omega_{GF}$, and to first order

$$d \log p_G = \tilde\Psi_{GG}\,(d \log \mu - d \log A) + \tilde\Psi_{GF}\, d \log w.$$

**Proof.**

- *Blocks of $\tilde\Psi$.* Since the factor rows of $\tilde\Omega$ are zero,

    $$I - \tilde\Omega = \begin{pmatrix} I - \tilde\Omega_{GG} & -\tilde\Omega_{GF} \\ 0 & I \end{pmatrix}.$$

    This block upper-triangular matrix is invertible exactly when $I - \tilde\Omega_{GG}$ is. Its inverse is

    $$\begin{pmatrix} (I - \tilde\Omega_{GG})^{-1} & (I - \tilde\Omega_{GG})^{-1}\tilde\Omega_{GF} \\ 0 & I \end{pmatrix},$$

    which identifies $\tilde\Psi_{GG}$ and $\tilde\Psi_{GF}$.

- *Price system.* Taking logs of the pricing rule and differentiating with the chain rule gives, for each good $i$,

    $$d \log p_i = d \log \mu_i - d \log A_i + \sum_{j \in G} \tilde\Omega_{ij}\, d \log p_j + \sum_{f \in F} \tilde\Omega_{if}\, d \log w_f,$$

    that is,

    $$(I - \tilde\Omega_{GG})\, d \log p_G = d\log\mu - d\log A + \tilde\Omega_{GF}\, d \log w.$$

    Multiplying by $\tilde\Psi_{GG}$ gives the claim. ∎

## Depends on

- [Production network with markups](../productivity-and-misallocation/production-network-with-markups.md)

## Proof depends on

None.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Appendix D (proofs of Theorem 1 and Propositions 2–3) and Appendix E, the log-linearized price equations. Locators are to NBER Working Paper 24007, revised October 2020. Pages 63–64 and 72.
