# ODE method, two-timescale approximation and actor-critic

The ordinary-differential-equation method for stochastic approximation and its two-timescale extension, with the convergence of actor-critic algorithms as the main application.

- [Convergence of actor-critic algorithms with compatible features](convergence-of-actor-critic-algorithms.md)
- [Gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md)
- [Mean critic update and bias of TD($\lambda$) for average costs](mean-critic-update-for-average-cost-td-lambda.md)
- [Mean critic update of TD(1) with resets for average costs](mean-critic-update-for-td1-with-resets.md)
- [Borkar-Meyn hypotheses for synchronous stochastic approximation](borkar-meyn-hypotheses.md)
- [Block rescaling of stochastic approximation](block-rescaling-of-stochastic-approximation.md)
- [Uniform decay of the scaled ODEs on a time window](uniform-decay-of-the-scaled-odes.md)
- [Second moments and the rescaled noise martingale](second-moments-and-rescaled-martingale.md)
- [Almost sure tracking of the rescaled ODE](tracking-of-the-rescaled-ode.md)
- [Borkar-Meyn stability with tapering steps](borkar-meyn-stability.md)
- [Almost sure convergence to the equilibrium of the mean ODE](borkar-meyn-convergence.md)
- [Two-timescale stochastic approximation](two-timescale-stochastic-approximation.md)

## Scope of the ODE method

The synchronous recursion updates the full vector. In discounted Q-learning with a simulated successor for each state-action pair at every step, the limiting drift drops the immediate cost. Updating one pair at a time instead uses an asynchronous recursion. In Borkar and Meyn's asynchronous setting, each coordinate must have a positive lower update frequency and the accumulated steps must satisfy a balance condition. See also [Boundedness of asynchronous stochastic-approximation iterates](../boundedness-of-asynchronous-stochastic-approximation-iterate.md) for a separate criterion.

## Sources

- V. S. Borkar and S. P. Meyn, [*The O.D.E. Method for Convergence of Stochastic Approximation and Reinforcement Learning*](https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Papers_pdf/ode.pdf), SIAM Journal on Control and Optimization 38(2) (2000), 447-469, §3.2, pp. 457-458, for synchronous Q-learning and its limiting drift; §2.3, pp. 453-454, for the asynchronous update and its hypotheses.
- V. S. Borkar, [*Stochastic Approximation: A Dynamical Systems Viewpoint*](https://doi.org/10.1007/978-93-86279-38-5), Cambridge University Press and Hindustan Book Agency, 2008, Chapter 3 (Stability Criteria) for Borkar-Meyn stability and Chapter 2 for convergence of bounded iterates (not read; unverified).
