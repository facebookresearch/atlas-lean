# Convergence of the Wang-Landau Algorithm

With deterministic step sizes whose sum diverges and whose squares are summable, the Wang-Landau weights converge almost surely to the stratum probabilities, which encode the density of states; with summable step sizes the weights can freeze at a wrong value.

Let $\mathsf X$ be a finite set, $\pi$ a probability on $\mathsf X$ with $\pi(x)>0$ for all $x$, and $\mathsf X_1,\dots,\mathsf X_d$ a partition of $\mathsf X$ into nonempty strata, with $I(x)$ the index of the stratum containing $x$ and $\theta^\star_i=\pi(\mathsf X_i)$. For $\theta$ in the open simplex let $\pi_\theta(x)\propto\pi(x)/\theta_{I(x)}$, and let $P_\theta$ be the Metropolis-Hastings kernel with target $\pi_\theta$ and a fixed symmetric irreducible proposal $q$ with $q(x,x)>0$ for some $x$. Given step sizes $\gamma_t\in(0,1)$, the Wang-Landau algorithm draws $X_{t+1}\sim P_{\theta_t}(X_t,\cdot)$ and sets

$$
\theta_{t+1,i}=\theta_{t,i}\,\frac{1+\gamma_{t+1}\mathbf 1\{I(X_{t+1})=i\}}{1+\gamma_{t+1}\theta_{t,I(X_{t+1})}},\qquad i=1,\dots,d.
$$

(a) If $(\gamma_t)$ is deterministic and non-increasing with $\sum_t\gamma_t=\infty$ and $\sum_t\gamma_t^2 < \infty$, then for every initial state and every initial $\theta_0$ in the open simplex, $\theta_t\to\theta^\star$ almost surely, and the fraction of time spent in each stratum converges almost surely to $1/d$.

(b) If $\sum_t\gamma_t < \infty$, then for all $t$ and $i,j$, $\big|\log(\theta_{t,i}/\theta_{t,j})-\log(\theta_{0,i}/\theta_{0,j})\big|\le\sum_s\gamma_s$; hence for every initial $\theta_0$ with $\max_{i,j}\big|\log(\theta_{0,i}/\theta_{0,j})-\log(\theta^\star_i/\theta^\star_j)\big|>\sum_s\gamma_s$, the weights never converge to $\theta^\star$.

(c) In the flat-histogram variant, where $\gamma$ is held fixed at $\gamma>0$ until the empirical stratum frequencies since the last decrease are all within a prescribed tolerance $c>0$ of $1/d$, each such stage ends after a finite number of steps almost surely.

## Context

Wang-Landau sampling is a standard flat-histogram method for estimating densities of states and free energies over wide energy ranges; this theorem gives the step-size conditions under which it is provably correct and explains the failure of overly fast schedules.

## Depends on

None.

## Proof depends on

None.

## Expansion

To first order in $\gamma$ the update is a stochastic approximation scheme with mean field $h_i(\theta)=\theta_i\big(\pi_\theta(\mathsf X_i)-\sum_j\theta_j\pi_\theta(\mathsf X_j)\big)$, which on the open simplex vanishes exactly at $\theta^\star$, where every stratum has mass $1/d$ under $\pi_\theta$. Uniform ergodicity of $P_\theta$ on compact subsets of the open simplex, solutions of the Poisson equation that are Lipschitz in $\theta$, and a Lyapunov function for the mean ODE give convergence once the iterates are shown to stay away from the boundary of the simplex, which Fort et al. prove by a self-stabilizing argument. Part (b) follows because each update multiplies one ratio $\theta_i/\theta_j$ by at most $1+\gamma_{t+1}$ and $\log(1+\gamma)\le\gamma$. Part (c) is the Jacob-Ryder argument that, at fixed $\gamma$, under-visited strata gain weight geometrically until they are visited. The prerequisites are stochastic approximation with Markovian noise, Poisson equations for uniformly ergodic kernels, and Lyapunov stability of ordinary differential equations.

## Sources

- G. Fort, B. Jourdain, E. Kuhn, T. Lelievre, G. Stoltz, Convergence of the Wang-Landau algorithm, Math. Comp. 84 (2015) 2297-2327. [doi:10.1090/S0025-5718-2015-02952-4](https://doi.org/10.1090/S0025-5718-2015-02952-4)
- P. E. Jacob, R. J. Ryder, The Wang-Landau algorithm reaches the flat histogram criterion in finite time, Ann. Appl. Probab. 24 (2014) 34-53. [doi:10.1214/12-AAP913](https://doi.org/10.1214/12-AAP913)
