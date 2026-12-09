# Characteristic values and linear stability of delayed neural fields

**Model.** On an open bounded set $\Omega \subset \mathbb R^d$, $p$ neural populations have membrane potentials $V(r,t) \in \mathbb R^p$ obeying

$$\partial_t V(r,t) = -L_0V(r,t) + \int_\Omega J(r,\bar r)\,S\big(V(\bar r, t - \tau(r,\bar r))\big)\,d\bar r + I^{\mathrm{ext}}(r,t),$$

where $L_0 = \operatorname{diag}(l_1,\dots,l_p)$ with $l_i > 0$, $S(x) = (S(\sigma_i(x_i - h_i)))_i$ with the normalized logistic sigmoid $S(z) = 1/(1 + e^{-z})$ of the source's Eq (2), so that $S:\mathbb R\to(0,1)$ is increasing and smooth with bounded derivatives of all orders (the linearization and the nonlinear stability step use that $S$ is $C^2$ with bounded first and second derivatives), $J \in L^2(\Omega^2,\mathbb R^{p\times p})$, and the delay matrix $\tau$ is continuous with maximum $\tau_m$ (e.g. $\tau_{ij}(r,\bar r) = c\,\|r - \bar r\|$). The phase space is $C([-\tau_m,0], L^2(\Omega,\mathbb R^p))$. Delayed and undelayed equations share the same stationary (persistent) states $V_f$. Linearizing at $V_f$ gives $\dot U = -L_0U + \int_\Omega J(r,\bar r)DS(V_f(\bar r))\,U(\bar r, t-\tau(r,\bar r))\,d\bar r$, with generator $\mathcal A$ and solution semigroup $(T(t))_{t\ge0}$.

**Characteristic values.** For $\lambda\in\mathbb C$ let $J(\lambda)U(r) = \int_\Omega J(r,\bar r)DS(V_f(\bar r))e^{-\lambda\tau(r,\bar r)}U(\bar r)\,d\bar r$, a compact operator on $L^2$, and $\Delta(\lambda) = \lambda\,\mathrm{Id} + L_0 - J(\lambda)$. The characteristic values are the $\lambda$ for which $\Delta(\lambda)$ is not injective.

**Theorem.**
1. $\Sigma_{\mathrm{ess}}(\mathcal A) = \Sigma(-L_0) = \{-l_1,\dots,-l_p\}$.
2. $\Sigma(\mathcal A)$ is at most countable and equals $\Sigma(-L_0)$ together with the characteristic values; each characteristic value outside $\Sigma(-L_0)$ is an isolated eigenvalue with finite-dimensional generalized eigenspace.
3. For every $\varepsilon > 0$, only finitely many characteristic values satisfy $\Re\lambda \ge -\min_i l_i + \varepsilon$.
4. $(T(t))$ is norm continuous for $t > \tau_m$, and $0$ is asymptotically stable for the linearized equation if and only if $\max\Re\,\Sigma_p(\mathcal A) < 0$; in that case the persistent state $V_f$ is asymptotically stable for the nonlinear equation.

## Proof depends on

- [Essential Spectrum add compact](../../../../../Analysis/not-yet-classified/essential-spectrum/essential-spectrum-add-compact.md)

## Expansion

The spectrum of $\mathcal A$ is linked to that of the family $L_\lambda = -L_0 + J(\lambda)$ on the Hilbert space $L^2$: $\lambda \in \Sigma_{\mathrm{ess}}(\mathcal A)$ iff $\lambda \in \Sigma_{\mathrm{ess}}(L_\lambda)$, and the essential spectrum is invariant under the compact perturbation $J(\lambda)$, giving part 1. Analytic Fredholm theory, applied to $(\lambda+L_0)^{-1}J(\lambda)$ on the open half-plane $\Re\lambda > -\min l_i$, makes the characteristic values there isolated, and $\|(\lambda+L_0)^{-1}J(\lambda)\| < 1$ for $|\lambda|$ large in each closed half-plane $\Re\lambda \ge -\min l_i + \varepsilon$, which confines the characteristic values in it to a bounded set and so to finitely many points (part 3). Because the generator is neither sectorial nor of pure point spectrum, the step from spectrum to semigroup decay uses eventual norm continuity: for such semigroups the growth bound equals the spectral bound. Linear stability passes to the nonlinear equation by a variation-of-constants estimate inside the bounded absorbing set of trajectories.

## Remarks

The source states part 3 for the open half-plane itself (Veltz and Faugeras, Section 3.1.1, Corollary 3.5): "Card Σ(A) ∩ {λ ∈ ℂ, ℜλ > −l} < ∞ where l = min_i l_i." Its proof ends: "This relationship states that the CVs λ satisfying ℜλ > −l are located in a bounded set of the right part of ℂ; given that the CV are isolated, there is a finite number of them." In Section 3.1.2, before Corollary 3.7, it adds: "Notice that because of corollary 3.5, the supremum in (5) is in fact a max."

Corollary 3.5 is false as stated: characteristic values are isolated in the open half-plane but can accumulate on its boundary line, so part 3 above is stated for every closed half-plane $\Re\lambda \ge -\min_i l_i + \varepsilon$, where the source's bounded-set argument does give finiteness. A counterexample to the source's form: take $\Omega = (0,1)$, $p = 1$, $l_1 = 1$, $\sigma = 1$, $h = 0$, zero input, constant delay $\tau \equiv 1$, and $J(r,\bar r) = \sum_{n \ge 1} 2^{-n} e_n(r)e_n(\bar r)$ with $e_n(r) = \sqrt2\cos(n\pi r)$. Then $J \in L^2$, $J$ annihilates constants, so $V_f = 0$ is stationary, $DS(0) = \tfrac14$, and $\lambda$ is a characteristic value exactly when $(\lambda+1)e^{\lambda} = 2^{-n}/4$ for some $n$. Each of these equations has one root $\lambda_n \in (-1, 0)$, as $(\lambda+1)e^{\lambda}$ increases from $0$ to $1$ on $[-1, 0]$, and $\lambda_n \to -1$: infinitely many characteristic values have $\Re\lambda > -1 = -\min_i l_i$.

## Sources

- R. Veltz, O. Faugeras, "Stability of the stationary solutions of neural field equations with propagation delays", Journal of Mathematical Neuroscience 1 (2011) 1, Section 2 (model, Eq (1)), Definition 3.2, Lemma 3.3, Proposition 3.4, Corollaries 3.5, 3.7 and 3.8 and Lemma 3.6, <https://doi.org/10.1186/2190-8567-1-1>, PMCID PMC3280889.
