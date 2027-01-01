# The first Dirichlet mode and the neutral Wright–Fisher transform

Kill the neutral Wright–Fisher diffusion without mutation when it hits $0$ or $1$.
Write $f_{0,0}(x,y;t)$ for the continuous Lebesgue density on $(0,1)$ of the
interior part of its transition kernel. For $a,b>0$, let $f_{a,b}$ denote the
transition density of the neutral diffusion with mutation drift
$\tfrac12(a(1-x)-bx)$.

The principal Dirichlet eigenvalue of $L_0=\tfrac12 x(1-x)\partial_x^2$ is
$-1$, with eigenfunction $h(x)=x(1-x)$: $L_0h=-h$ on $(0,1)$ and
$h(0)=h(1)=0$. Here the principal eigenvalue corresponds to the smallest
decay rate of the killed diffusion. For $0<x,y<1$ and $t>0$, the space-time
Doob transform by $(t,x)\mapsto e^t h(x)$ satisfies

$$e^t\frac{h(y)}{h(x)} f_{0,0}(x,y;t)=f_{2,2}(x,y;t).$$

Thus the transformed kernel has total mass one and its backward generator on
twice continuously differentiable test functions is

$$L_{2,2}f(x)=\tfrac12 x(1-x)f''(x)+(1-2x)f'(x),\qquad 0<x<1.$$

## Depends on

- [Backward generator of the Wright–Fisher diffusion with selection](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)
- [Transition kernel of the neutral Wright–Fisher diffusion](../construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md)
- [Wright–Fisher generator with two-way mutation](../wright-fisher-diffusion-with-mutation/mutation-generator.md)
- [Mutation Wright–Fisher transition kernel and canonical path measure](../construction-and-markov-properties-of-wright-fisher/construction-of-the-neutral-wright-fisher-diffus/mutation-wf-transition-kernel-and-canonical-path.md)

## Proof depends on

- [Decay of heterozygosity](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-heterozygosity.md)
- [The neutral Gegenbauer series identifies the Wright–Fisher kernel](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/identification-of-the-kimura-series-with-the-neu.md)
- [Orthonormal normalization of shifted Jacobi polynomials](../construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/jacobi-and-gegenbauer-polynomials-on-0-1.md)
- [Jacobi series of the Wright–Fisher transition density with mutation](../construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/jacobi-series-of-the-mutation-transition-density.md)

## Sources

- R. Griffiths, P. A. Jenkins and D. Spanò, *Wright-Fisher diffusion bridges*, [arXiv:1703.00208v3](https://arxiv.org/abs/1703.00208v3) (2017), §2, (1), §2.1, (2)–(4), and §3.2, (25) and the generator calculation through the first paragraph of p. 18.
- T. E. Huillet, *A branching diffusion model of selection: from the neutral Wright-Fisher case to the one including mutations*, [arXiv:1107.2504v1](https://arxiv.org/abs/1107.2504v1) (2011), §2.5, pp. 14–15, the transition law following (14) and the neutral case (17); §4.1, pp. 17–18, the killed spectrum. The arXiv listing states that the paper is to appear in International Mathematical Forum (listing read 2026-12-21).
