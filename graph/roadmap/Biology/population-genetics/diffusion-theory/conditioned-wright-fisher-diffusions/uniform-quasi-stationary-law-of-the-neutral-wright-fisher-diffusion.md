# The uniform law is quasi-stationary for the neutral Wright–Fisher diffusion

Let $K_t$ be the [neutral Wright–Fisher kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md) on $[0, 1]$, the transition kernel of the diffusion with generator $\frac12x(1 - x)\partial_x^2$ whose endpoints $0$ and $1$ are absorbing, and write $|A|$ for the Lebesgue measure of a Borel set $A$. For every $t \ge 0$ and every Borel set $A \subseteq (0, 1)$,

$$\int_0^1 K_t(x, A)\,dx = e^{-t}|A|.$$

Taking $A = (0, 1)$: started from the uniform law on $(0, 1)$, the process lies in $(0, 1)$ at time $t$ with probability $e^{-t}$. Dividing by $e^{-t}$: its conditional law at time $t$, given that it lies in $(0, 1)$, is again the uniform law on $(0, 1)$. So the uniform law on $(0, 1)$ is a quasi-stationary law of the diffusion, with absorption rate $1$. At $t = 0$ the identity reads $|A| = |A|$, because $K_0$ is the identity kernel.

## Depends on

- [Transition kernel of the neutral Wright–Fisher diffusion](../construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md)

## Proof depends on

- [The neutral Gegenbauer series identifies the Wright–Fisher kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/identification-of-the-kimura-series-with-the-neu.md)
- [Convergence and PDEs of the neutral Gegenbauer series](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-1955-eigen-series-convergence-and-pde-for.md)

## Expansion

1. For $t > 0$ the identification page gives $K_t(x, A) = \int_A p_t(x, y)\,dy$ for Borel $A \subseteq (0, 1)$, with $p_t$ the Gegenbauer series, so by Tonelli $\int_0^1 K_t(x, A)\,dx = \int_A \bigl(\int_0^1 p_t(x, y)\,dx\bigr)\,dy$.
2. At fixed $t > 0$ the series converges uniformly in $x$, so it may be integrated term by term in $x$. With $g(x) = x(1 - x)$ and $C_0^{(3/2)} = 1$, orthogonality of the Gegenbauer polynomials for the weight $g$ gives $\int_0^1 g(x)C_{i-1}^{(3/2)}(1 - 2x)\,dx = 0$ for $i \ge 2$, while the term $i = 1$ is $6g(x)e^{-t}$ and $\int_0^1 6g(x)\,dx = 1$. Hence $\int_0^1 p_t(x, y)\,dx = e^{-t}$ for every $y$, which gives the identity.

## Sources

- T. E. Huillet, A branching diffusion model of selection: from the neutral Wright–Fisher case to the one including mutations, arXiv:1107.2504v1 (2011): Section 2.3, equation (8) (the Yaglom limit is the normalised eigenfunction $v_1$ of the forward operator for the first eigenvalue $\lambda_1$), Section 2.5, after equation (16) (for the neutral diffusion $\lambda_1 = 1$, $u_1(x) = x(1 - x)$ and $v_1 \equiv 1$, so the quasi-stationary Yaglom limit is uniform), and Section 4.1 (the spectral expansion of the neutral transition density in the eigenfunctions $u_k$, $v_k$ with eigenvalues $k(k + 1)/2$, and the leading-order tail $6e^{-t}x(1 - x)$ of the absorption time). The arXiv listing states the paper is to appear in International Mathematical Forum (arXiv:1107.2504v1, listing read 2026-12-19). <https://arxiv.org/abs/1107.2504v1>
- S. Méléard and D. Villemonais, Quasi-stationary distributions and population processes, Probab. Surveys 9 (2012), 340–410: Section 2, Definitions 2 and 3 (Yaglom limit and quasi-stationary distribution), and Section 2.1, Propositions 1 and 2 (a quasi-limiting law is quasi-stationary, and started from a quasi-stationary law the absorption time is exponential), stated for a process absorbed at a single point; here the two endpoints together form the absorbing set. The proof of Proposition 1 obtains the absorption probability from the quasi-stationary law as a limit of ratios of survival probabilities, which the leading-order tail $6e^{-t}x(1 - x)$ of Huillet (Section 4.1) makes $e^{-s}$ at time $s$. <https://doi.org/10.1214/11-PS191>
