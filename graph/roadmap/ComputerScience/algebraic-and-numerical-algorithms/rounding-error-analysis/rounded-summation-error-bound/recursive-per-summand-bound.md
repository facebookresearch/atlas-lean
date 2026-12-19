# Per-summand error bound for recursive summation

Let $x_1,\ldots,x_N$ be real numbers with $N\ge2$. In left-to-right summation take $t_1=x_1$ exactly. For $2\le k\le N$ suppose the addition incurs no overflow or underflow and gives

$$t_k=(t_{k-1}+x_k)(1+\delta_k),\qquad |\delta_k|\le u,$$

where $u>0$ is the unit roundoff. Assume $(N-1)u<1$, and write $\gamma_m=mu/(1-mu)$ for $1\le m\le N-1$.

Then there are real perturbations $\theta_1,\ldots,\theta_{N-1}$ with $|\theta_m|\le\gamma_m$ such that

$$t_N=(x_1+x_2)(1+\theta_{N-1})+\sum_{j=3}^N x_j(1+\theta_{N-j+1}).$$

The first two inputs share a single perturbation. For $N=2$ the trailing sum is empty.

## Depends on

None.

## Proof depends on

- [Rounding factors in recursive summation](recursive-rounding-factors.md)
- [Products of rounding factors stay within $\gamma_n$](rounding-factor-product-bound.md)

## Sources

- N. J. Higham, [*The accuracy of floating point summation*](https://nhigham.com/wp-content/uploads/2023/10/high93s.pdf), *SIAM Journal on Scientific Computing* 14 (1993), pp. 784–785, (1.2) and §2, (2.1)–(2.5), especially (2.3) and the comment after (2.5) on the common factor; p. 784 for the product estimate.
- N. J. Higham and T. Mary, *A new approach to probabilistic rounding error analysis*, [authors' manuscript, MIMS EPrint 2018.33](https://eprints.maths.manchester.ac.uk/2673/1/paper.pdf), §2, Lemma 2.2, p. 4, for the restriction on the number of factors. [Journal edition](https://doi.org/10.1137/18M1226312), *SIAM Journal on Scientific Computing* 41 (2019), A2815–A2835 (not read; unverified).
