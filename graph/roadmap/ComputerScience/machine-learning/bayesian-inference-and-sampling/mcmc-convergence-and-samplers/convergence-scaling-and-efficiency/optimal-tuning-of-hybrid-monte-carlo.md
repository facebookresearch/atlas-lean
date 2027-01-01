# Optimal tuning of Hamiltonian Monte Carlo: acceptance rate 0.651

For Hamiltonian Monte Carlo on high-dimensional product targets with leapfrog step proportional to dimension to the minus one quarter, the acceptance probability has an explicit limit and efficiency is maximized at acceptance 0.651.

**Theorem (Beskos–Pillai–Roberts–Sanz-Serna–Stuart).** Let $\pi_d(x)=\prod_{i\le d}e^{-V(x_i)}/Z$ on $\mathbb{R}^{d}$ with $V\in C^4(\mathbb{R},[0,\infty))$ whose force $F=-V'$ has first three derivatives uniformly bounded. Run Hamiltonian Monte Carlo with momentum $N(0,I_d)$, leapfrog step $h=\ell d^{-1/4}$ and $\lfloor T/h\rfloor$ leapfrog steps for fixed $T>0$, started from $\pi_d$, and let $\Delta_d$ be the energy error of the proposal. Let $\Sigma=\lim_{h\to0}h^{-4}E[\Delta(x,h)^2]$ be the per-coordinate constant of the source (Proposition 3.4), and assume $\Sigma>0$. Then

$$
\lim_{d\to\infty}E\bigl[\min\{1,e^{-\Delta_d}\}\bigr]=a(\ell)=2\,\Phi\Bigl(-\frac{\ell^2\sqrt\Sigma}2\Bigr),
$$

and the cost measure (expected leapfrog steps per accepted proposal, proportional to $d^{1/4}/(\ell\,a(\ell))$) is asymptotically minimized at the $\ell$ with $a(\ell)\approx0.651$, independently of $V$.

Nondegeneracy $\Sigma>0$ is an assumption: for the harmonic oscillator with $T$ a full period, the leading modified-energy difference vanishes. Comparisons with MALA or random-walk Metropolis based on the $d^{1/4}$ step scaling are heuristic and conditional on comparable mixing per proposal.

## Expansion

Recall the leapfrog integrator, its reversibility and volume preservation, and the HMC accept–reject step. Show that the energy error over a fixed time decomposes as a sum over coordinates of terms of order $h^2$ with an asymptotically normal fluctuation, and that, by the exactness of HMC, its mean is asymptotically half its variance, giving the form of $a(\ell)$. Compute $\Sigma$ from the second-order modified energy and optimize the efficiency criterion.

## Depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md)

## Proof depends on

- [Hamiltonian Monte Carlo and the leapfrog transition kernel](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/hamiltonian-monte-carlo-and-leapfrog-kernel.md)
- [Symplecticity, volume preservation, and reversibility of Metropolis-adjusted HMC](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/wasserstein-curvature-and-mcmc-couplings/leapfrog-volume-preservation-and-hmc-reversibility.md)

## Sources

- A. Beskos, N. Pillai, G. Roberts, J.-M. Sanz-Serna and A. Stuart, *Optimal tuning of the hybrid Monte Carlo algorithm*, Bernoulli 19(5A) (2013), 1501–1534, <https://doi.org/10.3150/12-BEJ414>.
