# Exponential ergodicity of the bouncy particle sampler

The bouncy particle sampler, which moves straight, reflects off level sets of the potential and refreshes its velocity at a constant rate, leaves the target invariant and is exponentially ergodic under growth conditions.

**Theorem (Deligiannidis–Bouchard-Côté–Doucet).** Let $\pi(x)\propto e^{-U(x)}$ on $\mathbb{R}^d$, $d\ge2$, with $U\ge0$, and consider the bouncy particle sampler with velocities on the unit sphere $S^{d-1}$: between events $\dot X_t=V_t$; at rate $\langle\nabla U(X_t),V_t\rangle^+$ the velocity is reflected, $V\mapsto V-2\langle\nabla U,V\rangle\nabla U/|\nabla U|^2$; at constant rate $\lambda_{\mathrm{ref}}>0$ it is refreshed uniformly on $S^{d-1}$. Assume that the second partial derivatives of $U$ are locally Lipschitz, $\int|\nabla U|\,d\pi<\infty$, $\liminf_{|x|\to\infty}e^{U(x)/2}/\sqrt{|\nabla U(x)|}>0$, and that $V(x,v)=e^{U(x)/2}/\sqrt{\lambda_{\mathrm{ref}}+\langle\nabla U(x),-v\rangle^+}$ is bounded below by a positive constant. If either

1. $|\nabla U(x)|\to\infty$, $\limsup_{|x|\to\infty}\|\nabla^2U(x)\|\le\alpha_1<\infty$ and $\lambda_{\mathrm{ref}}>(2\alpha_1+1)^2$, or
2. $|\nabla U(x)|\to2\alpha_2>0$, $\limsup_{|x|\to\infty}\|\nabla^2U(x)\|<\infty$ and $\lambda_{\mathrm{ref}}\le\alpha_2/c_d$, where $c_d$ satisfies $F(c_d,d)\le\tfrac14$ for $F(u,d)=E[\phi_u(\vartheta)]$, where $\phi_u(\theta)=1/\sqrt{1+u\cos\theta}$ for $\theta\le\pi/2$ and $\phi_u(\theta)=0$ for $\theta>\pi/2$, with $\vartheta$ the angle between a fixed and a uniform unit vector,

then the bouncy particle sampler is $V$-uniformly ergodic.

Refreshment cannot be dropped: for an isotropic target, straight-line motion and reflections in the hyperplane orthogonal to $x$ both preserve the angular momentum $x\wedge v$, so without refreshment the process is not ergodic in any dimension $d\ge2$. Case 1 covers Gaussian-like tails and case 2 exponential-like tails; the source extends to thinner and heavier tails by state-dependent refreshment and transformations.

## Expansion

Compute the extended generator and verify invariance through the identity $(v\cdot\nabla U)^+-(R(x)v\cdot\nabla U)^+=v\cdot\nabla U$ and the invariance of the uniform law on $S^{d-1}$ under reflections and refreshment. Exhibit the reducibility of the refreshment-free process for isotropic Gaussians through conserved quantities. Prove a minorization on compact sets using refreshment and straight-line motion, and a geometric drift condition for a Lyapunov function combining $e^{U/2}$ with a velocity correction.

## Depends on

- [Meyn–Tweedie geometric ergodicity theorem](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/meyn-tweedie-geometric-ergodicity.md)

## Proof depends on

- [Meyn–Tweedie geometric ergodicity theorem](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/meyn-tweedie-geometric-ergodicity.md)
- [Geometric Foster–Lyapunov drift condition](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/foster-lyapunov-geometric-drift-condition.md)

## Sources

- G. Deligiannidis, A. Bouchard-Côté and A. Doucet, *Exponential ergodicity of the bouncy particle sampler*, Annals of Statistics 47(3) (2019), 1268–1287, <https://doi.org/10.1214/18-AOS1714>.
- A. Bouchard-Côté, S. J. Vollmer and A. Doucet, *The bouncy particle sampler: a nonreversible rejection-free Markov chain Monte Carlo method*, Journal of the American Statistical Association 113(522) (2018), 855–867, <https://doi.org/10.1080/01621459.2017.1294075>.
