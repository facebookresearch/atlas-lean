# Schrödinger refinement preserves a quantum partition of unity

Let $(M,g)$ be a closed smooth Riemannian manifold, let $\hbar>0$, and set $U=\exp(i\hbar\Delta_g/2)$ on the complex space $L^2(M,d\mathrm{vol}_g)$, with $\Delta_g=\operatorname{div}_g\nabla_g$ the nonpositive Laplace–Beltrami operator. Let $P_1,\ldots,P_K$ be real smooth functions, with $K\ge 1$, such that $\sum_{j=1}^K P_j(x)^2=1$ at every $x\in M$. Use $P_j$ also for multiplication by that function. For a nonnegative integer $n$ and each word $\epsilon=(\epsilon_0,\ldots,\epsilon_n)\in\{1,\ldots,K\}^{n+1}$, set

$$
P_\epsilon=P_{\epsilon_n}U P_{\epsilon_{n-1}}\cdots U P_{\epsilon_0},
$$

with $P_\epsilon=P_{\epsilon_0}$ when $n=0$. For each $s\in\{0,n\}$ the family $(U^{-s}P_\epsilon)_{\epsilon\in\{1,\ldots,K\}^{n+1}}$ is a quantum partition of unity, where $U^{-s}=(U^*)^s$.

## Depends on

- [Quantum partition of unity](quantum-partition-of-unity.md)

## Proof depends on

None.

## Sources

- Nalini Anantharaman and Stéphane Nonnenmacher, "Half-delocalization of eigenfunctions for the Laplacian on an Anosov manifold", Annales de l'Institut Fourier 57 (2007), 2465–2523, doi:10.5802/aif.2340, §§2.2.1–2.2.2, equations (2.4)–(2.5) and the resolution of the identity following (2.5), p. 2474.
