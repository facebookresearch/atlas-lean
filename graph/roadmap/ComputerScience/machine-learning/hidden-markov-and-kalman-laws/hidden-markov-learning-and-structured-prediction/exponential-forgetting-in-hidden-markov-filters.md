# Uniform exponential forgetting of the initial law in strongly mixing hidden Markov filters

When the signal kernel of a hidden Markov model satisfies a two-sided minorization, filters from different initial laws merge geometrically in total variation, uniformly over all observation sequences.

**Theorem (uniform forgetting under strong mixing).** Let $(X_k,Y_k)_{k\ge0}$ be a hidden Markov model with signal space $\mathsf X$, transition kernel $Q$, and observation densities $g(x,y)$ with respect to a $\sigma$-finite measure, the observations being conditionally independent given the signal. Assume the strong mixing condition: there are a probability measure $\lambda$ on $\mathsf X$ and constants $0<\sigma^-\le\sigma^+<\infty$ with

$$
\sigma^-\lambda(A)\le Q(x,A)\le\sigma^+\lambda(A)\qquad\text{for all }x\in\mathsf X\text{ and measurable }A .
$$

For an observation sequence $y_0,y_1,\dots$ with $\int g(x,y_k)\lambda(dx)>0$ for every $k$, and initial laws $\mu,\nu$ for which the filters are defined, let $\phi_{\mu,n}$ and $\phi_{\nu,n}$ denote the filters $P(X_n\in\cdot\mid Y_{0:n}=y_{0:n})$. Then for every $n\ge1$,

$$
\|\phi_{\mu,n}-\phi_{\nu,n}\|_{\mathrm{TV}}\le\Big(1-\frac{\sigma^-}{\sigma^+}\Big)^{n},
$$

where $\|\cdot\|_{\mathrm{TV}}$ is the supremum over measurable sets of the difference of the two probabilities,

uniformly in the observations. For a finite state space the condition holds whenever all entries of the transition matrix are positive, with $\lambda$ uniform. Mere primitivity of the transition matrix with positive emission densities does not imply such observation-uniform forgetting.

## Expansion

Given the observations, the filter evolves by a sequence of Markov kernels obtained by reweighting $Q$ with likelihoods; writing the filter at time $n$ as the smoothing law of $X_0$ given $y_{0:n}$ pushed through the forward smoothing kernels $K_k(x,dx')\propto Q(x,dx')g(x',y_k)\beta_{k|n}(x')$, each kernel inherits the two-sided minorization with ratio $\sigma^-/\sigma^+$, so its Dobrushin coefficient is at most $1-\sigma^-/\sigma^+$, and the product of $n$ such coefficients bounds the distance. A primitive matrix with an unfavourable emission pattern can keep two filters apart for arbitrarily long observation sequences, which is why the hypothesis is two-sided minorization. A good expansion adds pages for the strong mixing condition, the forward kernels conditional on the observations, and Dobrushin's contraction coefficient.

## Depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [The forward algorithm computes the likelihood](../../probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md)
- [Consistency and asymptotic normality of maximum likelihood for hidden Markov models](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/hidden-markov-and-latent-structure-models/consistency-and-asymptotic-normality-of-maximum-likelihood-for-finite.md)

## Proof depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [The forward algorithm computes the likelihood](../../probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md)

## Sources

- O. Cappé, E. Moulines, T. Rydén, *Inference in Hidden Markov Models*, Springer Series in Statistics, Springer, 2005. Section 4.3 (forgetting of the initial condition under strong mixing conditions). <https://doi.org/10.1007/0-387-28982-8>
- F. Le Gland, L. Mevel, *Exponential forgetting and geometric ergodicity in hidden Markov models*, Mathematics of Control, Signals, and Systems 13(1):63-93, 2000. Sections 2-3 (exponential forgetting of the prediction filter and its use for the log-likelihood). <https://doi.org/10.1007/PL00009861>
