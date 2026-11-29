# Action integrals on invariant Lagrangian tori

On a Lagrangian submanifold of phase space, such as an invariant torus of an integrable system, the action $\oint p\cdot dq$ around a closed curve depends only on the curve's homology class. Einstein's quantum condition $\oint p\cdot dq\in h\mathbb Z$ is therefore a statement about the torus, not about coordinates.

Let $Q$ be a smooth manifold of dimension $n\ge1$, $M=T^*Q$ with its Liouville one-form $\lambda$ (in canonical coordinates $\lambda=\sum_ip_i\,dq^i$) and symplectic form $\omega=d\lambda$. Let $\Lambda\subset M$ be an embedded $n$-dimensional submanifold with $\omega|_\Lambda=0$ (Lagrangian). Then:

1. for piecewise $C^1$ closed curves $\gamma_0,\gamma_1$ in $\Lambda$ whose difference is the boundary of a piecewise smooth singular $2$-chain in $\Lambda$,

$$\oint_{\gamma_0}\lambda=\oint_{\gamma_1}\lambda ;$$

2. so $[\gamma]\mapsto\oint_\gamma\lambda$ is a well-defined group homomorphism $H_1(\Lambda;\mathbb Z)\to\mathbb R$;
3. if $\Lambda$ is diffeomorphic to the torus $T^n$ and $\gamma_1,\dots,\gamma_n$ represent a basis of $H_1(\Lambda;\mathbb Z)\cong\mathbb Z^n$, then the condition $\oint_\gamma\lambda\in h\mathbb Z$ for every closed curve $\gamma$ in $\Lambda$ (with $h>0$) holds if and only if $\oint_{\gamma_k}\lambda\in h\mathbb Z$ for $k=1,\dots,n$.

Einstein proposed item 3's condition in 1917 in place of the Sommerfeld–Epstein rule $\oint p_k\,dq_k=n_kh$, which depends on separating coordinates, and observed that it makes sense only when the motion fills invariant tori; for motion that explores a region of higher dimension no such condition can be stated. The semiclassical refinement adds Maslov-index terms, $\oint_{\gamma_k}\lambda=h(n_k+\alpha_k/4)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Pulled back to $\Lambda$, $d(\lambda|_\Lambda)=\omega|_\Lambda=0$, so $\lambda|_\Lambda$ is closed, and Stokes' theorem for the $2$-chain $c$ with $\partial c=\gamma_0-\gamma_1$ gives $\oint_{\gamma_0}\lambda-\oint_{\gamma_1}\lambda=\int_c d\lambda=0$. Additivity under concatenation gives item 2 (every class in $H_1$ of a manifold has piecewise smooth representatives). Item 3 follows from item 2 because every class is an integer combination of the basis. The invariant tori that make the condition applicable are supplied, for a Liouville-integrable system on a compact connected regular level set, by the Liouville–Arnold theorem.

## Sources

- A. Einstein, Zum Quantensatz von Sommerfeld und Epstein, *Verhandlungen der Deutschen Physikalischen Gesellschaft* 19 (1917) 82–92.
- A. D. Stone, Einstein's unknown insight and the problem of quantizing chaos, *Physics Today* 58 (2005) 37–43, [doi:10.1063/1.2062917](https://doi.org/10.1063/1.2062917).
