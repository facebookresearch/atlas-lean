# Three-handle construction

**Definition (Gao, Jekel, Kunnawalkam Elayavalli, and Patchell, §4, p. 12).** For a $\mathrm{II}_1$ factor $A$ and unitaries $u,v\in A$, write $W^*(u)$ and $W^*(u,v)$ for the von Neumann algebras they generate, and $L(\mathbb Z)$ for the group von Neumann algebra of $\mathbb Z$. The two operations used in the construction are the tracial amalgamated free products

$$
\begin{aligned}
\Omega_1(A,u) &= A *_{W^*(u)} \bigl(W^*(u)\otimes L(\mathbb Z)\bigr),\\
\Omega_2(A,u,v) &= A *_{W^*(u,v)} \bigl(W^*(u,v)\otimes L(\mathbb Z)\bigr).
\end{aligned}
$$

For the countable construction, start with a separable $\mathrm{II}_1$ factor $M_1$, meaning one with separable predual. Fix a bijection $\sigma=(\sigma_1,\sigma_2)$ from the positive integers to pairs of positive integers with $\sigma_1(n)\le n$. For each constructed stage $M_m$ with $m\ge 1$, let $\mathcal{U}(M_m)$ denote its unitary group. Choose a sequence $(u_{m,k},v_{m,k})_{k\ge 1}$ dense in $\mathcal{U}(M_m)\times\mathcal{U}(M_m)$ for the product $2$-norm topology, where $\|x\|_2=\tau(x^*x)^{1/2}$ for the normalized trace $\tau$ on $M_m$.

At stage $n$, put $(m,k)=\sigma(n)$ and view $(u_{m,k},v_{m,k})$ in $M_n$ via the stage inclusions. First set $A_n=\Omega_1(M_n,u_{m,k})$, then set $B_n=\Omega_1(A_n,v_{m,k})$. Let $a_n$ and $b_n$ denote the canonical Haar generators of the new $L(\mathbb Z)$ copies in the first and second steps, respectively, regarded as unitaries in $B_n$. The third step is $M_{n+1}=\Omega_2(B_n,a_n,b_n)$. The tracial von Neumann algebra inductive limit of the $M_n$ along these inclusions is a three-handle limit of $M_1$, denoted by $\Theta(M_1)$. This notation suppresses the choices of $\sigma$ and of the dense sequences.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)

## Sources

- D. Gao, D. Jekel, S. Kunnawalkam Elayavalli, and G. Patchell, [Exotic full factors via weakly coarse bimodules](https://arxiv.org/pdf/2602.00930v1), §4, p. 12, construction preceding Theorem 4.1.
