# Poisson-equation formula for steady-state parameter sensitivity

Consider a stochastic reaction network with $K$ reactions, stoichiometric vectors $\zeta_k$ and propensities $\lambda_k(x,\theta)$, modelled as a continuous-time Markov chain on a lattice state space $\mathcal E$ with generator $\mathbb Q_\theta$. Assume that for every $\theta'$ in a neighbourhood of $\theta$, $\mathcal E$ is irreducible and a single linear Foster–Lyapunov function $V\ge1$ with a single set of constants certifies ergodicity under the paper's growth conditions (so there is a unique stationary distribution $\pi_{\theta'}$ with uniform moment bounds near $\theta$). Let $f:\mathcal E\to\mathbb R$ be an output with polynomial growth, and assume $|\partial\lambda_k(x,\theta')/\partial\theta|$ is bounded on that neighbourhood by a single polynomial in $x$. (The source's Theorem 3.1 states Assumption 2.1 at $\theta$ alone; hypotheses at $\theta$ alone do not ensure finite moments or differentiability of $\mathbb E\,f(X_{\theta'}(t))$ near $\theta$—for example, birth rate $1+\theta^2 x^2$ and death rate $x$ satisfy the $\theta=0$ hypotheses but explode in finite time for every $\theta\ne0$, so $\frac{\partial}{\partial\theta}\mathbb E\,X_\theta(t)$ does not exist.) Let $X_\theta(t)$ be the chain started from a fixed state $x_0\in\mathcal E$. As in the source, the steady-state sensitivity is the long-time limit of the finite-time sensitivities,

$$
S_\theta(f)=\lim_{t\to\infty}\frac{\partial}{\partial\theta}\mathbb E\,f\big(X_\theta(t)\big).
$$

**Theorem.** The Poisson equation

$$
-\mathbb Q_\theta g=f-\langle f,\pi_\theta\rangle
$$

has a solution $g$, unique up to an additive constant, the limit defining $S_\theta(f)$ exists (so it does not depend on $x_0$), and

$$
S_\theta(f)=\sum_{k=1}^K\sum_{x\in\mathcal E}\frac{\partial\lambda_k(x,\theta)}{\partial\theta}\big(g(x+\zeta_k)-g(x)\big)\,\pi_\theta(x).
$$

The source adds that "under certain mild conditions" $S_\theta(f)$ also equals $\frac{\partial}{\partial\theta}\langle f,\pi_\theta\rangle$. That form needs $\pi_{\theta'}$ to exist and to depend differentiably on $\theta'$ near $\theta$, which hypotheses imposed at $\theta$ alone do not give: one species with birth rate $1+\theta^2x\log(1+x)$ and death rate $x$ satisfies them at $\theta=0$ (it is then an immigration–death chain with linear Lyapunov function $x+1$, and $\partial\lambda/\partial\theta=2\theta x\log(1+x)$ grows polynomially), but for $\theta\ne0$ the chain is non-explosive (the reciprocal birth rates have a divergent sum) and transient (the ratios $(1+\theta^2k\log(1+k))/(k+1)$ of birth to death rates tend to infinity), so it has no stationary distribution and $\langle f,\pi_{\theta}\rangle$ is defined only at $\theta=0$.

With the formula, steady-state sensitivities need no long Monte Carlo runs. Both $\pi_\theta$ and $g$ can be approximated on finite truncations $\mathcal E_n\uparrow\mathcal E$ by the stationary finite state projection (sFSP) method. Let $\mathrm{Bdry}(\mathcal E_n)=\{x\in\mathcal E_n:\lambda_k(x)>0\text{ and }x+\zeta_k\notin\mathcal E_n\text{ for some }k\}$. If the truncations grow uniformly with respect to $V$, i.e. there is $c\in(0,1)$ with $\min_{x\in\mathrm{Bdry}(\mathcal E_n)}V(x)\ge c\max_{x\in\mathrm{Bdry}(\mathcal E_n)}V(x)$ for all $n$, then the resulting estimates converge to $S_\theta(f)$ as $n\to\infty$.

## Depends on

- [Stationary finite state projection for the chemical master equation](../../../stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/mathematical-programming-bounds-for-the-cme/slack-reactant-truncation-of-the-chemical-master-equation/stationary-finite-state-projection-for-the-chemical-master-equation.md)

## Proof sketch

Write $\Psi(x,t)=\mathbb E_x f(X_\theta(t))$. The finite-time sensitivity has the representation $\frac{\partial}{\partial\theta}\mathbb E f(X_\theta(t))=\sum_k\mathbb E\int_0^t\partial_\theta\lambda_k(X_\theta(s),\theta)\big(\Psi(X_\theta(s)+\zeta_k,t-s)-\Psi(X_\theta(s),t-s)\big)\,ds$, which the source takes from Gupta, Rathinam and Khammash (2018, Theorem 3.3). The Foster–Lyapunov conditions give exponential ergodicity, $|\Psi(x,t)-\langle f,\pi_\theta\rangle|\le\beta V_m(x)e^{-ct}$ for a polynomial Lyapunov function $V_m$, and moments bounded uniformly in time. So the integrand decays exponentially in $t-s$, the law of $X_\theta(s)$ may be replaced by $\pi_\theta$ as $t\to\infty$, and the limit is $\sum_k\sum_x\partial_\theta\lambda_k(x)\,\pi_\theta(x)\int_0^\infty\big(\Psi(x+\zeta_k,s)-\Psi(x,s)\big)ds$. Dynkin's formula applied to $g$ along two copies of the chain started at $x$ and $x+\zeta_k$ identifies the last integral with $g(x+\zeta_k)-g(x)$.

## Related topics

- [Stochastic reaction networks](../../../stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/README.md)

## Sources

- Patrik Dürrenberger, Ankit Gupta and Mustafa Khammash, "A finite state projection method for steady-state sensitivity analysis of stochastic reaction networks", *The Journal of Chemical Physics* 150 (2019), 134101, <https://doi.org/10.1063/1.5085271>. Preprint version: arXiv:1812.04299 (2018), Section 1 (definition (defn_ssparamsens) of $S_\theta(f)$ as a long-time limit), Assumption 2.1, Poisson equation (defn_poiss_eqn1), Theorem 3.1 (formula (exact_sens_formula)), Proposition 3.3 (convergence of the sFSP estimates under uniform growth of the truncations), <https://doi.org/10.48550/arXiv.1812.04299>.
