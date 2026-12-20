# The ODE method for stability and convergence of stochastic approximation

If the scaled limit of the mean field of a stochastic approximation has the origin as a globally stable equilibrium, the iterates are almost surely bounded, and then they converge to the globally stable equilibrium of the mean ODE.

**Theorem (Borkar–Meyn ODE method).** Consider $x_{n+1} = x_n + a_n \bigl( h(x_n) + M_{n+1} \bigr)$ in $\mathbb{R}^d$, where $h$ is Lipschitz, $(M_n)$ is a martingale-difference sequence with $\mathbb{E}[\|M_{n+1}\|^2 \mid \mathcal{F}_n] \le K(1 + \|x_n\|^2)$, and the steps satisfy $\sum_n a_n = \infty$ and $\sum_n a_n^2 < \infty$. Assume that the limit

$$
h_\infty(x) = \lim_{r \to \infty} \frac{h(r x)}{r}
$$

exists uniformly on compact sets and that the origin is a globally asymptotically stable equilibrium of $\dot x = h_\infty(x)$. Then $\sup_n \|x_n\| < \infty$ almost surely. If, in addition, $\dot x = h(x)$ has a unique globally asymptotically stable equilibrium $x^*$, then $x_n \to x^*$ almost surely. The theorem concerns the synchronous recursion displayed above. Applications to reinforcement learning are conditional on putting the algorithm in this form: for example, synchronous Q-learning, in which every state-action pair is updated at every step with martingale noise of the stated growth, has a scaled limit $h_\infty$ obtained by setting the rewards to zero. Asynchronous Q-learning, which updates one pair per step, is covered only by the asynchronous extension of the method, which additionally needs every pair to be updated infinitely often with comparable frequencies (balanced step sizes); an action that is never updated keeps its initial value.

## Expansion

The boundedness proof rescales the iterates on blocks of ODE time of fixed length whenever they exceed a threshold, compares the rescaled iterates with trajectories of $\dot x = h_r(x) = h(rx)/r$, which converge to those of the limit ODE, and uses the global stability of the origin for $h_\infty$ to show the norms shrink by a constant factor on each such block. Once bounded, the classical ODE method (asymptotic pseudotrajectories) yields convergence. The criterion is due to Borkar and Meyn (2000). Pages needed: the scaled ODEs $h_r$ and their convergence to $h_\infty$, the block rescaling argument, the martingale noise bound on blocks, and the convergence of bounded stochastic approximation to the globally stable equilibrium.

## Depends on

- [Boundedness of asynchronous stochastic-approximation iterates](../boundedness-of-asynchronous-stochastic-approximation-iterate.md)

## Proof depends on

- [Boundedness of asynchronous stochastic-approximation iterates](../boundedness-of-asynchronous-stochastic-approximation-iterate.md)

## Sources

- V. S. Borkar, *Stochastic Approximation: A Dynamical Systems Viewpoint*, Cambridge University Press and Hindustan Book Agency, 2008, Chapter 3 (Stability Criteria), the Borkar-Meyn stability theorem, with Chapter 2 for convergence of bounded iterates. <https://doi.org/10.1007/978-93-86279-38-5>
