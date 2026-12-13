# Mutant subpopulation sizes in supercritical branching populations under power-law mutation rates

**Model.** Traits are the vertices $V$ of a directed graph $(V,E)$ with wild type $0$, finite except in the infinite-path case of the first theorem (the source proves its Theorems 2.7 and 2.9 for finite graphs and applies Theorem 2.9 to the infinite path $V=\mathbb N_0$ in Corollary 2.10). A cell of trait $v$ divides at rate $\alpha(v)$ and dies at rate $\beta(v)$, with net growth rate $\lambda(v) = \alpha(v) - \beta(v)$ and $\lambda(0) > 0$; at each division, each daughter independently mutates along an edge $(v,u)$ with probability $\mu^{(n)}(v,u)$. Edges carry labels $\ell(v,u) > 0$ and the *power-law mutation regime* is

$$n^{\ell(v,u)}\,\mu^{(n)}(v,u) \longrightarrow \mu(v,u) \in (0,\infty).$$

Start from one wild-type cell, let $Z^{(n)}_v(t)$ be the number of trait-$v$ cells, $W$ the random variable of the source's construction (its (4.6)): the almost-sure limit of the natural positive martingale of an auxiliary birth–death process with rates $\alpha(0)$, $\beta(0)$ that does not depend on $n$, with law $\mathrm{Ber}(\lambda(0)/\alpha(0))\otimes\mathrm{Exp}(\lambda(0)/\alpha(0))$ (the event $\{W>0\}$ is the long-time survival of the wild-type lineage), and use the time scale $\mathfrak{t}^{(n)}_t = t\log n/\lambda(0)$, at which the wild type reaches size $n^t$. For $v \in V$ let $t(v)$ be the minimal total label along walks from $0$ to $v$, and $\theta(v)$ the maximal number of neutral traits ($\lambda = \lambda(0)$) among the heads $v(1),\dots,v(k)$ of such a minimal walk $(0=v(0),v(1),\dots,v(k)=v)$ (the wild type $v(0)=0$ is not counted).

**Theorem (stochastic exponents).** For $0 < T_1 < T_2$, the exponents $X^{(n)}_v(t) = \lambda(0)\log^+ Z^{(n)}_v(\mathfrak{t}^{(n)}_t)/\log n$ satisfy

$$\big(X^{(n)}_v(t)\big)_{v\in V,\,t\in[T_1,T_2]} \longrightarrow \mathbf{1}_{\{W>0\}}\big(x_v(t)\big)_{v\in V,\,t\in[T_1,T_2]}$$

in probability in $L^\infty$, in each of the following two cases, with the deterministic limits $x_v$ given there:

- if $\lambda(v) \le \lambda(0)$ for all $v$, then $x_v(t) = \lambda(0)\,(t - t(v))_+$;
- on the infinite path $0 \to 1 \to 2 \to \cdots$ with $\inf_i \ell(i,i+1) > 0$, $x_i(t) = \lambda_{\max}(i)\,(t - \tilde t(i))_+$ with $\lambda_{\max}(i) = \max_{j\le i}\lambda(j)$ and $\tilde t(i) = \sum_{j<i}\ell(j,j+1)\lambda(0)/\lambda_{\max}(j)$.

**Walk weights.** For a walk $\gamma = (0 = v(0), v(1), \dots, v(k))$ in $(V,E)$ let $t(\gamma) = \sum_{j<k}\ell(v(j),v(j+1))$ be its length, $t_\gamma(i) = \sum_{j<i}\ell(v(j),v(j+1))$, $\theta(\gamma)$ the number of neutral heads $v(i)$, $1 \le i \le k$, with $\lambda(v(i)) = \lambda(0)$, and $\sigma_1 < \dots < \sigma_{\theta(\gamma)}$ their positions. Set

$$w_{\mathrm{neut}}(\gamma) = \prod_{\substack{1\le i\le k\\ \lambda(v(i))=\lambda(0)}}\frac{2\alpha(v(i-1))\,\mu(v(i-1),v(i))}{\lambda(0)}, \qquad w_{\mathrm{del}}(\gamma) = \prod_{\substack{1\le i\le k\\ \lambda(v(i))<\lambda(0)}}\frac{2\alpha(v(i-1))\,\mu(v(i-1),v(i))}{\lambda(0)-\lambda(v(i))},$$

let $I_\gamma(t)$ be the $\theta(\gamma)$-dimensional volume of $\{(s_1,\dots,s_{\theta(\gamma)}) : t_\gamma(\sigma_i) \le s_i \text{ for all } i,\ s_1 \le s_2 \le \dots \le s_{\theta(\gamma)} \le t\}$ ($I_\gamma \equiv 1$ if $\theta(\gamma) = 0$), and

$$w_\gamma(t) = w_{\mathrm{del}}(\gamma)\,w_{\mathrm{neut}}(\gamma)\,I_\gamma(t),$$

which depends on $t$ exactly when $\gamma$ visits a neutral trait. The set of *admissible walks* is $A(v) = \{\gamma \text{ from } 0 \text{ to } v : t(\gamma) = t(v),\ \theta(\gamma) = \theta(v)\}$.

**Theorem (first-order sizes, non-increasing growth).** If $\lambda(v) \le \lambda(0)$ for all $v$, then for $v \ne 0$, $t > t(v)$ and $s \in \mathbb{R}$, $Z^{(n)}_v(\mathfrak{t}^{(n)}_t + s)$ is of exact order $n^{t-t(v)}\log^{\theta(v)}(n)\,e^{\lambda(0)s}$: divided by this quantity it converges in probability, uniformly for $(t,s)$ in compact subsets of $(t(v),\infty)\times\mathbb{R}$, to $W\sum_{\gamma\in A(v)}w_\gamma(t)$. On the random time scale at which the wild type (or the total population) first reaches $n^t$, the same holds with $W$ replaced by $\mathbf{1}_{\{W>0\}}$.

## Expansion

The wild type grows like $W e^{\lambda(0)t}$, so at time $\mathfrak{t}_t$ it has produced about $n^{t-\ell}$ mutants along an edge of label $\ell$, each founding a family growing at rate $\lambda(v)$. When no mutant outgrows the wild type, every subpopulation inherits the wild type's growth exponent and appears with delay equal to the cheapest cumulative label $t(v)$; neutral intermediates contribute an extra $\log n$ factor each, because a neutral subpopulation keeps producing the next mutants at a rate proportional to its own size throughout a window of length $\log n$. With faster mutants, the slope of $x_v$ switches to the largest growth rate among its ancestors once that ancestor's contribution dominates, which gives the recursive piecewise-linear description.

For a general graph, Theorem 2.9 of the source proves the same convergence with a deterministic, continuous, non-decreasing, piecewise linear limit $x_v$ defined by a recursion over the times at which a trait starts to grow or is overtaken by a faster-growing ancestor; this page states only the two cases above, in which that recursion has the closed forms given.

## Sources

- Vianney Brouard, "Genetic composition of supercritical branching populations under power law mutation rates", The Annals of Applied Probability 35 (2025), 3717–3772, <https://doi.org/10.1214/25-aap2160>; numbering as in arXiv:2309.12055: Definition of walks and their weights (2.3), Definition of admissible walks, Theorems 2.7 and 2.9, Corollaries 2.10 and 2.12.
