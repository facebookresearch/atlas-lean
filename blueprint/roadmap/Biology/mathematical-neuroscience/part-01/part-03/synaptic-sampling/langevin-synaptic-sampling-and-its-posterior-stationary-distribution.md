# Langevin synaptic sampling and its posterior stationary distribution

**Setting.** A network with continuous parameters $\theta = (\theta_1, \dots, \theta_M)$ (synaptic weights, possibly also other plasticity variables) models inputs $\mathbf x \in \mathcal X$ through a generative model $p_{\mathcal N}(\mathbf x \mid \theta)$, and $p_{\mathcal S}(\theta)$ is a prior on the parameters (structural constraints such as sparsity or bounded weights). Here $M$ is a nonnegative integer, parameters lie in $\mathbb R^M$ with its usual Borel structure and Lebesgue measure, and $\mathcal X$ is an arbitrary measurable space equipped with a sigma-finite reference measure $\nu$. Counting reference measures permit discrete input patterns, and Lebesgue reference measures permit continuous inputs; no topology on $\mathcal X$ is required. The posterior is $p(\theta \mid \mathbf x) \propto p_{\mathcal S}(\theta)\, p_{\mathcal N}(\mathbf x \mid \theta)$.

Write $p(\mathbf x,\theta)=p_{\mathcal S}(\theta)p_{\mathcal N}(\mathbf x\mid\theta)$. The prior is strictly positive, twice continuously differentiable, integrable, and normalized against parameter Lebesgue measure. For every input the likelihood is strictly positive and twice continuously differentiable in the parameters; for every parameter vector it is integrable and normalized against $\nu$. Fix an input $\mathbf x$ for which $p(\mathbf x,\cdot)$ is integrable. The conditional posterior is defined by
$$
p(\theta\mid\mathbf x)=
\frac{p(\mathbf x,\theta)}{\int_{\mathbb R^M}p(\mathbf x,\eta)\,d\eta}.
$$
All parameter integrals below use Lebesgue measure.

**Dynamics.** Fix a temperature $T > 0$ and a sampling-speed function $b > 0$. Each parameter evolves by the Itô stochastic differential equation

$$d\theta_i = \Bigl( b(\theta_i)\, \frac{\partial}{\partial \theta_i} \log p_{\mathcal S}(\theta) + b(\theta_i)\, \frac{\partial}{\partial \theta_i} \log p_{\mathcal N}(\mathbf x \mid \theta) + T\, b'(\theta_i) \Bigr) dt + \sqrt{2 T\, b(\theta_i)}\; dW_i, \qquad i = 1, \dots, M,$$

with independent standard Wiener processes $W_i$.

The dynamics is represented by any conservative continuous-path time-homogeneous Markov realization of the martingale problem for this SDE. Its generator on compactly supported twice continuously differentiable functions is
$$
L_Tf(\theta)=\sum_{i=1}^M
\left[
\left(
b(\theta_i)\partial_i\log p_{\mathcal S}(\theta)
+b(\theta_i)\partial_i\log p_{\mathcal N}(\mathbf x\mid\theta)
+Tb'(\theta_i)
\right)\partial_i f(\theta)
+Tb(\theta_i)\partial_i^2f(\theta)
\right].
$$
For every deterministic starting parameter vector $\theta$, the realization has a probability law $P_\theta$, starts at $\theta$ almost surely, has continuous paths for all finite nonnegative times, and is strongly adapted to a filtration $F_t$. Its probability-preserving transition kernels $\kappa_t$ have identity transition at time zero and satisfy Chapman–Kolmogorov composition. The one-time law of $X_t$ under $P_\theta$ is $\kappa_t(\theta,\cdot)$, and for every bounded measurable $f$,
$$
\mathbb E_{P_\theta}[f(X_{s+t})\mid F_s]
=\int f(\eta)\,\kappa_t(X_s,d\eta)
\quad\text{almost surely}.
$$
For every compactly supported twice continuously differentiable $f$,
$$
f(X_t)-f(X_0)-\int_0^t L_Tf(X_u)\,du
$$
is a martingale under every $P_\theta$.

**Theorem.** Let $p(\mathbf x, \theta)$ be a strictly positive joint probability density, integrable with total mass one against $\nu\otimes d\theta$, continuous and twice continuously differentiable in $\theta$ for each input, let $b$ be strictly positive and twice continuously differentiable, and assume $\mathcal Z = \int p(\theta \mid \mathbf x)^{1/T}\, d\theta < \infty$ (automatic for $T = 1$). Finiteness here is expressed by integrability of $p(\cdot\mid\mathbf x)^{1/T}$. Under the factorization, normalization, fixed-input integrability, and conservative realization conditions above, the evidence is strictly positive, the posterior is integrable with total mass one, and the tempered posterior is integrable with $\mathcal Z>0$. Then the dynamics above leaves invariant the tempered posterior

$$p^*(\theta) = \frac{1}{\mathcal Z}\, p(\theta \mid \mathbf x)^{1/T}, \qquad \mathcal Z = \int p(\theta \mid \mathbf x)^{1/T}\, d\theta,$$

and $p^*$ defines a probability measure that is the unique stationary distribution of the sampling dynamics. Invariance means that every transition kernel $\kappa_t$ preserves this measure; uniqueness is among all probability measures preserved by every $\kappa_t$. For $T = 1$ and constant $b$ the stationary law is exactly the posterior $p(\theta \mid \mathbf x)$, with $\mathcal Z=1$ and equality of both densities and their measures; larger $T$ flattens it whenever the corresponding tempered density is integrable. Precisely, for every $U\ge T$ with integrable $p(\cdot\mid\mathbf x)^{1/U}$ and every $\theta,\eta$ with $p(\eta\mid\mathbf x)\le p(\theta\mid\mathbf x)$, writing $p_T^*$ and $p_U^*$ for the normalized densities at those temperatures,
$$
1\le \frac{p_U^*(\theta)}{p_U^*(\eta)}
\le \frac{p_T^*(\theta)}{p_T^*(\eta)}.
$$

## Expansion

Because the coordinates decouple in the diffusion term, it suffices to check stationarity of the Fokker–Planck equation coordinate by coordinate. With drift $A_i = b(\theta_i)\, \partial_i \log p(\theta \mid \mathbf x) + T b'(\theta_i)$ and diffusion coefficient $D_i = T b(\theta_i)$, the stationary probability current $A_i \pi - \partial_i (D_i \pi)$ vanishes when $b\, \partial_i \log p(\theta \mid \mathbf x)\, \pi = T b\, \partial_i \pi$, that is $\partial_i \log \pi = T^{-1} \partial_i \log p(\theta \mid \mathbf x)$, which gives $\pi \propto p(\theta \mid \mathbf x)^{1/T}$. The correction term $T b'(\theta_i)$ is exactly what allows a parameter-dependent sampling speed (for example slowing very large or very small weights) without moving the stationary distribution. Strict positivity of the target gives uniqueness. In the online version the log-likelihood gradient is replaced by $N$ times the gradient for the currently presented input, which approximates the batch dynamics when the sampling speed is small relative to one sweep through the data.

## Sources

- D. Kappel, S. Habenschuss, R. Legenstein, W. Maass, "Network Plasticity as Bayesian Inference", PLoS Computational Biology (2015), Methods, "Learning a posterior distribution through stochastic synaptic plasticity", Eqs. (12)–(14) and Theorem 1; online approximation Eqs. (15)–(18). <https://doi.org/10.1371/journal.pcbi.1004485> (PMC4636322).
