# First-order sizes of the mutant subpopulations

**Model.** Let $V$ be a finite set of traits with wild type $0$ and a directed mutation graph
without self-loops, such that every trait is reachable from $0$. A trait-$v$ cell divides at rate
$\alpha(v)\ge0$ and dies at rate $\beta(v)\ge0$, with net growth rate
$\lambda(v)=\alpha(v)-\beta(v)$ and $\lambda(0)>0$. An edge $(v,u)$ has label
$\ell(v,u)>0$ and limiting mutation weight $\mu(v,u)>0$. At each division, the two daughters mutate
independently. A daughter mutates from $v$ to $u$ with probability $p_n(v,u)\ge0$ on an outgoing
edge $(v,u)$, never jumps off the graph, and keeps trait $v$ with probability
$1-\sum_{(v,u)}p_n(v,u)$; the outgoing mutation probabilities sum to at most $1$, and

$$
n^{\ell(v,u)}p_n(v,u)\longrightarrow\mu(v,u)
$$

on every edge. Start from one wild-type cell and write $Z_v^{(n)}(t)$ for the number of trait-$v$
cells. Assume $\lambda(v)\le\lambda(0)$ for every $v$.

For a walk $\gamma=(0=v(0),v(1),\ldots,v(k)=v)$, put

$$
t(\gamma)=\sum_{j<k}\ell(v(j),v(j+1)),
$$

and let $\theta(\gamma)$ be the number of heads $v(i)$, $1\le i\le k$, with
$\lambda(v(i))=\lambda(0)$. Define $t(v)$ as the smallest $t(\gamma)$ among walks from $0$ to
$v$, and $\theta(v)$ as the largest $\theta(\gamma)$ among those shortest walks. The admissible
walks $A(v)$ are the walks attaining both values.

For an admissible walk, let $\sigma_1<\cdots<\sigma_{\theta(\gamma)}$ be the positions of its
neutral heads and $t_\gamma(i)=\sum_{j<i}\ell(v(j),v(j+1))$. Set

$$
w_{\mathrm{neut}}(\gamma)=
 \prod_{\substack{1\le i\le k\\\lambda(v(i))=\lambda(0)}}
 \frac{2\alpha(v(i-1))\mu(v(i-1),v(i))}{\lambda(0)},
\qquad
w_{\mathrm{del}}(\gamma)=
 \prod_{\substack{1\le i\le k\\\lambda(v(i))<\lambda(0)}}
 \frac{2\alpha(v(i-1))\mu(v(i-1),v(i))}{\lambda(0)-\lambda(v(i))}.
$$

Let $I_\gamma(t)$ be the volume of the set

$$
\left\{(s_1,\ldots,s_{\theta(\gamma)}):
 t_\gamma(\sigma_i)\le s_i,\quad s_1\le\cdots\le s_{\theta(\gamma)}\le t\right\},
$$

with $I_\gamma(t)=1$ when $\theta(\gamma)=0$, and put
$w_\gamma(t)=w_{\mathrm{del}}(\gamma)w_{\mathrm{neut}}(\gamma)I_\gamma(t)$.
Use the deterministic time scale

$$
\mathfrak t_t^{(n)}=\frac{t\log n}{\lambda(0)},
$$

and let $\eta_t^{(n)}$ and $\sigma_t^{(n)}$ be the first times at which the wild-type population
and the total population, respectively, reach $n^t$; a level that is never reached has hitting
time $0$.

**Theorem.** The processes for all $n$ can be coupled on one probability space with the birth-death
process $Z_0$ having division rate $\alpha(0)$ and death rate $\beta(0)$, started from one cell and
with all mutation probabilities set to zero, and a random variable $W$ such that

$$
e^{-\lambda(0)t}Z_0(t)\longrightarrow W
$$

almost surely. Writing $q=\lambda(0)/\alpha(0)$, $W$ is $0$ with probability $1-q$, and
conditional on being positive it is exponential with rate $q$. For every $v\ne0$, every compact
$K\subset(t(v),\infty)\times\mathbb R$ and every $\varepsilon>0$,

$$
\mathbb P\!\left(
 \sup_{(t,s)\in K}\left|
 \frac{Z_v^{(n)}(\mathfrak t_t^{(n)}+s)}
      {n^{t-t(v)}(\log n)^{\theta(v)}e^{\lambda(0)s}}
 -W\sum_{\gamma\in A(v)}w_\gamma(t)
 \right|\ge\varepsilon\right)\longrightarrow0.
$$

The same convergence holds with $\mathfrak t_t^{(n)}$ replaced by either
$\eta_t^{(n)}$ or $\sigma_t^{(n)}$, and with $W$ replaced by
$\mathbf 1_{\{W>0\}}$.

## Remarks

The stochastic-exponent limits for non-increasing growth rates and for the mono-directional path
are stated on the pages [Stochastic exponents under non-increasing growth rates](../../stochastic-exponents-of-growth-le.md)
and [Stochastic exponents on the mono-directional path](../../stochastic-exponents-path.md).

## Sources

- Vianney Brouard, "Genetic composition of supercritical branching populations under power law
  mutation rates", *The Annals of Applied Probability* 35 (2025), 3717–3772,
  <https://doi.org/10.1214/25-aap2160>; numbering as in arXiv:2309.12055v3: definitions of walks,
  admissible walks and their weights in Section 2, Theorem 2.7, Definition 4.2 and Eq. (4.6).
