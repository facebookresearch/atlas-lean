# Gamma-convergence and fundamental minimizer theorem

On a metric space $(X, d)$, a sequence of functionals $\mathcal{F}_n : X \to [-\infty, +\infty]$ $\Gamma$-converges to $\mathcal{F}$ when every sequence satisfies the liminf lower bound and every target admits a recovery sequence; combined with equicoercivity, every cluster point of almost-minimizers minimizes $\mathcal{F}$.

Let $(X, d)$ be a metric space and let $\mathcal{F}_n, \mathcal{F} : X \to [-\infty, +\infty]$ ($n \in \mathbb{N}$). We say that $\{\mathcal{F}_n\}$ $\Gamma$-converges to $\mathcal{F}$ in $(X, d)$ (written $\mathcal{F}_n \xrightarrow{\Gamma} \mathcal{F}$) if for every $u \in X$:

- **($\Gamma$-liminf inequality)** for every sequence $u_n \to u$ in $(X, d)$, $\mathcal{F}(u) \le \liminf_{n \to \infty} \mathcal{F}_n(u_n)$;
- **($\Gamma$-limsup / recovery sequence)** there exists a sequence $\bar{u}_n \to u$ in $(X, d)$ such that $\limsup_{n \to \infty} \mathcal{F}_n(\bar{u}_n) \le \mathcal{F}(u)$.

(For a continuous parameter $\varepsilon \to 0^+$, $\mathcal{F}_\varepsilon \xrightarrow{\Gamma} \mathcal{F}$ means $\mathcal{F}_{\varepsilon_n} \xrightarrow{\Gamma} \mathcal{F}$ along every sequence $\varepsilon_n \to 0^+$.) The family $\{\mathcal{F}_n\}$ is equicoercive if for every $t \in \mathbb{R}$ there exists a compact set $K_t \subseteq X$ such that $\{u \in X : \mathcal{F}_n(u) \le t\} \subseteq K_t$ for all $n$.

**Fundamental theorem of $\Gamma$-convergence.** Suppose $X$ is nonempty, $\mathcal{F}_n \xrightarrow{\Gamma} \mathcal{F}$ in $(X, d)$ and $\{\mathcal{F}_n\}$ is equicoercive. Then $\mathcal{F}$ is lower semicontinuous and attains its minimum on $X$, the infima converge,

$$
\min_{u \in X} \mathcal{F}(u) = \lim_{n \to \infty} \inf_{u \in X} \mathcal{F}_n(u),
$$

and if $\min_{u \in X} \mathcal{F}(u) < +\infty$ and $\{u_n\} \subset X$ is a sequence of almost-minimizers satisfying $\mathcal{F}_n(u_n) \le \inf_X \mathcal{F}_n + \delta_n$ with $\delta_n \to 0^+$, then $\{u_n\}$ is precompact in $(X, d)$ and every cluster point $u$ of $\{u_n\}$ is a global minimizer of $\mathcal{F}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [G. Dal Maso, *An Introduction to $\Gamma$-Convergence*, Progress in Nonlinear Differential Equations and Their Applications 8, Birkhäuser, 1993](https://doi.org/10.1007/978-1-4612-0327-8), Chapter 4, Proposition 4.1 and Chapter 7, Theorem 7.8.
- [A. Braides, *$\Gamma$-Convergence for Beginners*, Oxford Lecture Series in Mathematics and Its Applications 22, Oxford University Press, 2002](https://doi.org/10.1093/acprof:oso/9780198507840.001.0001), Chapter 1, Theorem 1.21.
