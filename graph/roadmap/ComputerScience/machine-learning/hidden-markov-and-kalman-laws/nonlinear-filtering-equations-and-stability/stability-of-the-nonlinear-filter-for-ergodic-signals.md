# Van Handel: stability of the nonlinear filter for ergodic signals under nondegenerate observations

If the signal is ergodic in total variation and the observations have a strictly positive density, the nonlinear filter forgets any initial law absolutely continuous with respect to the invariant law.

**Theorem (van Handel).** Let $(X_n,Y_n)_{n\ge0}$ be a hidden Markov model with Polish signal space $E$, signal transition kernel $P$ with invariant probability $\pi$, and observation kernel $\Phi(z,dy)=g(z,y)\varphi(dy)$ for a probability $\varphi$ and a strictly positive measurable $g$ (nondegenerate observations), the observations being conditionally independent given the signal. Assume ergodicity: $\|P^n(z,\cdot)-\pi\|_{\mathrm{TV}}\to0$ for $\pi$-almost every $z$. For an initial law $\mu$ let $\Pi^\mu_n=P^\mu(X_n\in\cdot\mid Y_0,\dots,Y_n)$, computed by the filtering recursion. Then

$$
\|\Pi^\mu_n-\Pi^\pi_n\|_{\mathrm{TV}}\xrightarrow[n\to\infty]{}0\quad P^\mu\text{-a.s.}\iff\|P^\mu(X_n\in\cdot)-\pi\|_{\mathrm{TV}}\xrightarrow[n\to\infty]{}0 .
$$

In particular every $\mu\ll\pi$ is stable in this sense; stability holds for every initial law $\mu$ if and only if the signal is Harris recurrent and aperiodic; and if $P^\mu(X_n\in\cdot)$ and $P^\nu(X_n\in\cdot)$ both converge to $\pi$ in total variation, then $\|\Pi^\mu_n-\Pi^\nu_n\|_{\mathrm{TV}}\to0$ both $P^\mu$-a.s. and $P^\nu$-a.s.

## Expansion

Filter stability is reduced to triviality of the tail sigma-field of the signal conditioned on the observations, viewed as a Markov chain in a random environment; nondegeneracy of the observations permits the exchange of intersection and supremum of sigma-fields, and ergodicity of the signal then forces the conditional tail to be trivial. A continuous-time analogue holds under separate hypotheses in the cited paper and is not stated here. A good expansion adds pages for the filtering recursion with an observation density, conditional tail sigma-fields and the exchange lemma.

## Depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [The forward algorithm computes the likelihood](../../probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md)

## Proof depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [The forward algorithm computes the likelihood](../../probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md)
- [Atar-Zeitouni: observation-uniform Lyapunov exponent bound for finite-state nonlinear filters](exponential-stability-of-the-nonlinear-filter.md)

## Sources

- R. van Handel, *The stability of conditional Markov processes and Markov chains in random environments*, The Annals of Probability 37(5):1876-1925, 2009 (numbering as in arXiv:0801.4366v2). Assumptions 3.1-3.2, Lemma 5.1, Theorem 5.2 and Corollaries 5.3-5.4. <https://doi.org/10.1214/08-AOP448>
