# Linear factor model of asset returns

A description of returns in which each asset's return is its mean plus a linear combination of a few common mean-zero factors plus an idiosyncratic error uncorrelated with the factors. Strict and approximate variants restrict the errors and underlie arbitrage pricing theory.

**Setting.** Assets are indexed by $i=1,2,\dots$ (finitely or countably many), with returns $r_i\in L^2(P)$, and $K\ge1$ is a fixed integer.

**Definition (K-factor model).** Returns follow a linear $K$-factor model if there are random variables $f=(f_1,\dots,f_K)^\top$ in $L^2(P)$ with $E[f]=0$ and positive definite covariance matrix, constants $a_i\in\mathbb{R}$, loadings $b_i\in\mathbb{R}^K$ and errors $e_i$ with

$$
r_i=a_i+b_i^\top f+e_i,\qquad E[e_i]=0,\qquad \operatorname{Cov}(e_i,f_k)=0\quad(k=1,\dots,K).
$$

Then $a_i=E[r_i]$. The model has strict factor structure if the $e_i$ are pairwise uncorrelated with $\operatorname{Var}(e_i)\le\bar\sigma^2<\infty$ for all $i$, and approximate factor structure if instead the largest eigenvalue of the covariance matrix of $(e_1,\dots,e_n)$ is bounded uniformly in $n$.

**Conventions.** Factors are determined only up to an invertible linear transformation, with loadings transformed inversely. Strict factor structure implies approximate factor structure with bound $\bar\sigma^2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Ross, The arbitrage theory of capital asset pricing (1976)](https://doi.org/10.1016/0022-0531(76)90046-6) (strict factor structure).
- [Chamberlain and Rothschild, Arbitrage, Factor Structure, and Mean-Variance Analysis on Large Asset Markets (1983)](https://doi.org/10.2307/1912275) (approximate factor structure).
