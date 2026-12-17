# MAP objective for overcomplete sparse coding with a factorial prior

Let $M>N\ge 1$ be integers, let $\Phi\in\mathbb R^{N\times M}$ be a fixed dictionary with one atom per column, and fix $\epsilon,\lambda>0$. Let $S:\mathbb R\to\mathbb R$ be measurable with $0<\int_{\mathbb R}e^{-\lambda S(t)}\,dt<\infty$. Give the coefficient vector $a=(a_1,\ldots,a_M)$ independent coordinates, each with density proportional to $e^{-\lambda S(t)}$. Conditional on $a$, let the observation have a Gaussian density with mean $\Phi a$ and covariance $\epsilon^2 I_N$, where $I_N$ is the identity matrix. For each observed $x\in\mathbb R^N$, the maximizers of the posterior density obtained by multiplying the likelihood and prior and normalizing are exactly the minimizers over $a\in\mathbb R^M$ of

$$
\frac{1}{2\epsilon^2}\lVert x-\Phi a\rVert_2^2+\lambda\sum_{i=1}^M S(a_i),
$$

where $\lVert\cdot\rVert_2$ is the Euclidean norm. In particular, $S(t)=|t|$ gives independent Laplace coordinates and an absolute-value penalty.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. J. Garrigues and B. A. Olshausen, "Learning Horizontal Connections in a Sparse Coding Model of Natural Images", Advances in Neural Information Processing Systems 20 (NeurIPS 2007), proceedings version https://proceedings.neurips.cc/paper_files/paper/2007/file/f61d6947467ccd3aa5af24db320235dd-Paper.pdf, §2, p. 2 (observation model), and §3.3.1, equation (4), p. 4 (factorial-prior MAP objective).
