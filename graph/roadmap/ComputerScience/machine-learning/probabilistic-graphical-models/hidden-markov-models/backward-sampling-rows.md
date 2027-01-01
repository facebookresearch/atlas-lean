# Backward sampling from forward weights

Let $h$ be a [hidden Markov model](hmm.md) with finite state set $S$ and
[nonnegative real weights](nonneg.md): initial weights $\pi$, transitions $a$ and emissions $e$.
None of the three need be normalized. Fix $T\in\mathbb N$ and observations $x_0,\ldots,x_T$. Use the
[forward weights](forward.md) $\alpha_0(s)=\pi(s)e(s,x_0)$ and, for $0\le t < T$,

$$
D_t(j)=\sum_{s\in S}\alpha_t(s)a(s,j),\qquad
\alpha_{t+1}(j)=D_t(j)e(j,x_{t+1}).
$$

Suppose $L=\sum_j\alpha_T(j)>0$. Fix any probability mass function $q_*$ on $S$. The
**forward-filtering backward-sampling (FFBS)** rule starts at time $T$ with weights
$\alpha_T(j)/L$. At times $t=T-1,\ldots,0$, given the entire sampled suffix starting with
$j$ at time $t+1$, it uses the row

$$
B_t(j,s)=
\begin{cases}
\alpha_t(s)a(s,j)/D_t(j),&D_t(j)>0,\\
q_*(s),&D_t(j)=0.
\end{cases}
$$

Each categorical draw is exact, with fresh independent randomness. The resulting product of
sampling weights for a path $z=(z_0,\ldots,z_T)$ is

$$
F(z)=\frac{\alpha_T(z_T)}{L}\prod_{t=0}^{T-1} B_t(z_{t+1},z_t).
$$

For $T=0$ the product is empty. The rule specifies no posterior when $L=0$.

## Depends on

- [Hidden Markov model](hmm.md)
- [Hidden Markov models with nonnegative weights](nonneg.md)
- [Forward variables of a hidden Markov model](forward.md)

## Proof depends on

None.

## Sources

- M. D. Rasmussen, M. J. Hubisz, I. Gronau and A. Siepel,
  [*Genome-wide inference of ancestral recombination graphs*](https://journals.plos.org/plosgenetics/article?id=10.1371/journal.pgen.1004342),
  PLOS Genetics 10(5) (2014), e1004342, pp. 20–21, equations (21)–(23). The paper specifies
  draws by proportional weights. Here the indices start at zero and $q_*$ specifies a row even
  when there is nothing to normalize.
