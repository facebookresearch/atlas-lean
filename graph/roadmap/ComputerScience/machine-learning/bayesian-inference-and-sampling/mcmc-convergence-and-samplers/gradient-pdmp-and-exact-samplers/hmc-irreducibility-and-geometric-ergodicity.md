# Irreducibility and geometric ergodicity of Hamiltonian Monte Carlo

Hamiltonian Monte Carlo with the leapfrog integrator is irreducible and aperiodic for small step sizes, and geometrically ergodic for potentials that grow like a power between linear and quadratic and satisfy the growth, derivative and curvature bounds below.

**Theorem (Durmus–Moulines–Saksman).** Let $\pi\propto e^{-U}$ on $\mathbb{R}^d$ and let $P_{h,T}$ be the HMC kernel with $T\in\mathbb{N}^*$ leapfrog steps of size $h>0$, momentum $N(0,I_d)$ and Metropolis correction. For $\beta\in[0,1]$, say $U$ satisfies A1$(\beta)$ if $U\in C^1$, $\|\nabla U(q)-\nabla U(x)\|\le L_1\|q-x\|$ and $\|\nabla U(q)\|\le M_1(1+\|q\|^\beta)$.

1. (Irreducibility) If A1$(\beta)$ holds with $\beta<1$, or A1$(1)$ holds and $\{1+hL_1^{1/2}\vartheta_1(hL_1^{1/2})\}^T-1<1$ with $\vartheta_1(s)=1+s/2+s^2/4$, then $P_{h,T}$ is irreducible and aperiodic with Lebesgue measure as irreducibility measure, compact sets are small, and $\|\delta_qP^n_{h,T}-\pi\|_{TV}\to0$ for $\pi$-almost every $q$ (for every $q$ when in addition $U\in C^2$ and the displayed smallness condition holds).
2. (Geometric ergodicity) Suppose, for some constants $A_1,A_2,A_3,A_4,R_U>0$, that $\langle\nabla U(q),q\rangle\ge A_1\|q\|^m-A_2$ for all $q$, $U\in C^3$ with $\|D^kU(q)\|\le A_3(1+\|q\|)^{m-k}$ for $k=2,3$, and $D^2U(q)[\nabla U(q)\otimes\nabla U(q)]\ge A_4\|q\|^{3m-4}$ for $\|q\|\ge R_U$. If $m\in(1,2)$, then $P_{h,T}$ is $V_a$-uniformly geometrically ergodic for all $a>0$, $T$ and $h$, where $V_a(q)=e^{a\|q\|}$; if $m=2$, the same holds for $h\in(0,\bar S/T^{3/2})$ for some $\bar S>0$.

The smallness condition in part 1 holds, for example, when $hT\le\bar S$ with $\bar S=cL_1^{-1/2}$ and $c$ the positive root of $c\,\vartheta_1(c)=\log2$. Potentials growing faster than quadratically or slower than $\|q\|^{1+\epsilon}$ are outside part 2.

## Expansion

Recall the leapfrog map, its reversibility and volume preservation, and the exactness of HMC. Prove irreducibility by showing that for small $h$ the map from initial momentum to endpoint after $L$ steps is a bi-Lipschitz homeomorphism onto a neighbourhood (it need not be differentiable when $U$ is only $C^1$ with Lipschitz gradient), giving a density lower bound for the transition kernel on compact sets. Construct the Lyapunov function and verify a geometric drift condition by analyzing leapfrog trajectories started far out, using the growth of $\nabla U$. Apply the Meyn–Tweedie geometric ergodicity theorem.

## Depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md)

## Proof depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md)
- [Symplecticity, volume preservation, and reversibility of Metropolis-adjusted HMC](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/leapfrog-volume-preservation-and-hmc-reversibility.md)
- [Meyn–Tweedie geometric ergodicity theorem](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/meyn-tweedie-geometric-ergodicity.md)
- [Geometric Foster–Lyapunov drift condition](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/foster-lyapunov-geometric-drift-condition.md)

## Sources

- A. Durmus, É. Moulines and E. Saksman, *Irreducibility and geometric ergodicity of Hamiltonian Monte Carlo*, Annals of Statistics 48(6) (2020), 3545–3564, <https://doi.org/10.1214/19-AOS1941>.
