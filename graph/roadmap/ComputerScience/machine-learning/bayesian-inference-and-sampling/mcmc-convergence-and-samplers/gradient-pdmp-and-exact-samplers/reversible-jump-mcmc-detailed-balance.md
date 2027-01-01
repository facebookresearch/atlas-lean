# Green's reversible-jump MCMC satisfies detailed balance

Trans-dimensional moves built from a dimension-matching diffeomorphism and accepted with a Jacobian-corrected ratio give a Markov chain reversible with respect to a target on a union of spaces of different dimensions.

**Theorem (Green).** Let $\mathcal{X}=\bigsqcup_k\{k\}\times\mathbb{R}^{d_k}$ for a countable set of models $k$, and let $\pi(k,\theta)$ be a target density with respect to counting measure times Lebesgue measure. For each ordered pair of models $(k,k')$ fix finitely many move types $m$, each paired with a reverse move type $\bar m$ from $k'$ to $k$, chosen with probabilities $j_m(k,\theta)$ and $j_{\bar m}(k',\theta')$. A move of type $m$ from $(k,\theta)$ draws $u\in\mathbb{R}^{r}$ from a density $g_m(\cdot\mid\theta)$ and sets $(\theta',u')=h_m(\theta,u)$, where $h_m$ is a diffeomorphism onto its image with $d_k+r=d_{k'}+r'$ and $h_{\bar m}=h_m^{-1}$, the reverse move drawing $u'$ from $g_{\bar m}(\cdot\mid\theta')$. Accept with probability $\alpha_m=\min\{1,\rho_m\}$, where

$$
\rho_m=\frac{\pi(k',\theta')\,j_{\bar m}(k',\theta')\,g_{\bar m}(u'\mid\theta')}{\pi(k,\theta)\,j_m(k,\theta)\,g_m(u\mid\theta)}\Bigl|\det\frac{\partial(\theta',u')}{\partial(\theta,u)}\Bigr|
$$

when the denominator is positive, and $\alpha_m=0$ otherwise. Started from a state with $\pi(k,\theta)>0$, the chain stays in $\{\pi>0\}$, and the resulting kernel satisfies detailed balance with respect to $\pi$ on $\mathcal{X}$, hence leaves $\pi$ invariant.

## Expansion

Formulate Metropolis–Hastings on general state spaces with respect to a symmetric reference measure on pairs of states. Show that the forward and reverse moves define, through the change of variables $h$, a common reference measure on pairs $((k,\theta),(k',\theta'))$, with the Jacobian appearing in its density. Apply the general Metropolis–Hastings reversibility theorem with this reference measure.

## Depends on

- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)

## Proof depends on

- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)

## Sources

- P. J. Green, *Reversible jump Markov chain Monte Carlo computation and Bayesian model determination*, Biometrika 82(4) (1995), 711–732, <https://doi.org/10.1093/biomet/82.4.711>.
