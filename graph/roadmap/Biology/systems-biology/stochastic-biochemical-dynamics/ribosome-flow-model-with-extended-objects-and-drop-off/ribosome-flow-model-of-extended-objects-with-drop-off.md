# Ribosome flow model of extended objects with drop-off

The RFMEOD describes particles moving to the right without contact interactions ($q=r=1$). Fix integers $1\leq \ell\leq n$, positive hopping rates $\lambda_0,\ldots,\lambda_n$ and nonnegative drop-off rates $\alpha_1,\ldots,\alpha_n$. A particle of length $\ell$ reads at its leftmost site. Write $x_i(t)$ for the density of readers at site $i$ and $R(t)$ for the protein output rate.

**Coverage and states.** The $n\times n$ matrix $P$ has entry $P_{ij}=1$ when $j\leq i<j+\ell$ and zero otherwise. At a state $x$ the coverage $y=Px$ and the admissible set $H$ are given by

$$y_i=\sum_{j=\max(1,i-\ell+1)}^i x_j\quad(1\leq i\leq n),\qquad H=\{x\in[0,1]^n:Px\in[0,1]^n\}.$$

Use $y_j=0$ for $j>n$. The entry flux, hopping fluxes and losses are

$$f_0(x)=\lambda_0(1-y_\ell),\qquad f_i(x)=\lambda_i x_i(1-y_{i+\ell}),\qquad g_i(x)=\alpha_i x_i\quad(1\leq i\leq n).$$

**Trajectory predicate.** A pair of functions $x:\mathbb R\to\mathbb R^n$ and $R:\mathbb R\to\mathbb R$ satisfies the model exactly when, at every $t\geq 0$, $x(t)\in H$ and

$$\begin{aligned}
\dot x_i(t)&=f_{i-1}(x(t))-f_i(x(t))-g_i(x(t)) &&(1\leq i\leq n),\\
R(t)&=(\lambda_n+\alpha_n)x_n(t).
\end{aligned}$$

The derivative at zero is the right derivative. Neither function is constrained at negative times.

## Expansion

For a reader at any of the last $\ell$ sites, the coverage tested by the hopping flux is beyond the chain, so $f_i(x)=\lambda_i x_i$ there. At site $n$ the output counts both the exit flux $\lambda_n x_n$ and the drop-off flux $\alpha_n x_n$.

## Sources

- A. Jain and A. K. Gupta, *Modeling transport of extended interacting objects with drop-off phenomenon*, PLOS ONE 17(5) (2022), e0267858, §§2–3, Eqs. (1)–(11), and §§4–4.1, Eqs. (21)–(24). <https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0267858>
