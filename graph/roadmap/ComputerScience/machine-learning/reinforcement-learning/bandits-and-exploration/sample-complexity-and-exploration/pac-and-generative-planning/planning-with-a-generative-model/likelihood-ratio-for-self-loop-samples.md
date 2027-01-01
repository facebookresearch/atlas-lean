# Likelihood ratio for self-loop samples

Consider the three-layer alternatives $M_0=M(p)$ and $M_1=M(p+\alpha)$ with $0<p<p+\alpha\le 1$. Fix $z\in S\times A$ in the first layer. Make $t\ge 1$ independent calls to the generative model at the single action of $y_z$. Record a one for a return to $y_z$ and a zero for a transition to $b_z$.

For a binary record $w$ of length $t$ with $k$ ones, write $L_m(w)$ for its probability under $M_m$, $m\in\{0,1\}$. Then $L_0(w)>0$ and

$$
\frac{L_1(w)}{L_0(w)}=
\left(1+\frac{\alpha}{p}\right)^k
\left(1-\frac{\alpha}{1-p}\right)^{t-k}.
$$

A factor with exponent zero equals one, including when $p+\alpha=1$ and $k=t$.

## Depends on

- [Three-layer MDPs with self-loops](three-layer-mdps-with-self-loops.md)
- [Generative model of an MDP](generative-model-of-an-mdp.md)
- [Bernoulli distribution on the Booleans](../../../../../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-measure.md)
- [Bernoulli product measure on configuration space](../../../../../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)

## Proof depends on

- [Joint law of a finite independent family of random variables](../../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Mass of a configuration under a finite Bernoulli product measure, real form](../../../../../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/real-singleton.md)

## Sources

- M. G. Azar, R. Munos and H. J. Kappen, [*Minimax PAC bounds on the sample complexity of reinforcement learning with a generative model*](https://link.springer.com/content/pdf/10.1007/s10994-013-5368-1.pdf), *Machine Learning* 91 (2013), 325–349, doi:10.1007/s10994-013-5368-1, §4.2 (p. 343) for sampling at $y_z$; proof of Lemma 17 (pp. 344–345), definition of $L_m$ and the first display on p. 345, with $k$ counting self-transitions in that likelihood.
