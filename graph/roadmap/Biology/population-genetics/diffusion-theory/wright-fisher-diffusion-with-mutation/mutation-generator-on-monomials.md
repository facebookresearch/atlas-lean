# The mutation generator on monomials

Let $\theta_1, \theta_2 \in \mathbb{R}$ (Griffiths and Spanò assume $\theta_1, \theta_2 > 0$; the identities for arbitrary real $\theta_1, \theta_2$ are derived here), let $\theta = \theta_1 + \theta_2$, and let $L = L_{\theta_1, \theta_2}$ be the [Wright–Fisher generator with two-way mutation](mutation-generator.md), $Lf = \frac12x(1 - x)f'' + \frac12(\theta_1 - \theta x)f'$. Then $L1 = 0$ and, for every integer $n \ge 1$,

$$Lx^n = \tfrac12 n(n - 1 + \theta_1)\,x^{n-1} - \lambda_n x^n, \qquad \lambda_n = \tfrac12 n(n - 1 + \theta).$$

So for every integer $N \ge 0$, $L$ maps the real polynomials of degree at most $N$ into themselves, and its matrix in the basis $1, x, \ldots, x^N$ is upper triangular with diagonal entries $-\lambda_0, -\lambda_1, \ldots, -\lambda_N$, where $\lambda_0 = 0$.

## Remarks

The eigenvalues of this triangular matrix, counted with algebraic multiplicity, are its diagonal entries $-\lambda_0, \ldots, -\lambda_N$. They are distinct, since $\lambda_n - \lambda_{n-1} = n - 1 + \theta/2 > 0$, and the eigenfunctions are the orthonormal Jacobi polynomials of the [Jacobi eigenbasis](jacobi-eigenbasis-with-mutation.md). For $\theta_1 = \theta_2 = 0$ the same identity, $L_{0,0}x^n = \binom n2(x^{n-1} - x^n)$, is the [moment duality with Kingman's coalescent](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-pow.md), since [without mutation the mutation generator is the neutral generator](mutation-generator-zero-zero.md); there $\lambda_0 = \lambda_1 = 0$, with eigenfunctions $1$ and $x$, and the eigenfunctions of higher degree are the [Gegenbauer eigenfunctions](gegenbauer-eigenfunctions-without-mutation.md).

In the notation of Griffiths and Spanò, $x_1 = x$, $x_2 = 1 - x$, the rate $\alpha$ is $\theta_1$ and $\beta$ is $\theta_2$; this is the convention of their stationary density (1.2) and of (2.6), while their displayed generator (1.1) interchanges $\alpha$ and $\beta$ in the drift. Their (2.6) with $k = (n, 0)$ reads $Lg_{(n,0)} = \frac12(n + \theta - 1)\,n\,(g_{(n-1,0)} - g_{(n,0)})$ with $g_{(m,0)}(x) = \theta_{(m)}x^m/\alpha_{(m)}$, where $c_{(m)} = c(c + 1)\cdots(c + m - 1)$; dividing by $\theta_{(n)}/\alpha_{(n)}$ gives the display.

## Expansion

Statement prerequisites:

- [Wright–Fisher generator with two-way mutation](mutation-generator.md)

## Sources

- R. C. Griffiths and D. Spanò, "Diffusion processes and coalescent trees", in N. H. Bingham and C. M. Goldie (eds.), *Probability and Mathematical Genetics: Papers in Honour of Sir John Kingman*, London Mathematical Society Lecture Note Series 378, Cambridge University Press (2010), 358–379, <https://doi.org/10.1017/CBO9781139107174.017>: Section 2, (2.6), and Section 1, (1.1), (1.2) and (1.4). Section and equation numbers as in arXiv:1003.4650v1, <https://arxiv.org/abs/1003.4650>.
