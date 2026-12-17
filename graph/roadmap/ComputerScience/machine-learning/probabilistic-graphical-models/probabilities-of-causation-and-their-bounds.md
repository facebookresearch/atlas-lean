# Probabilities of causation and their bounds

This node collects the probabilities of causation for binary treatment $X$ and outcome $Y$ in a finite
structural causal model and their bounds.

## Expansion

The statement dependencies define finite recursive structural causal models, $\mathrm{PN}$, and $\mathrm{PNS}$. Consistency relates the factual outcome to the potential outcome at the factual treatment value. In the remaining items, $X$ and $Y$ are distinct binary endogenous treatment and outcome variables, $Y_a$ is the outcome with only the equation for $X$ replaced by $X=a$ for $a\in\{0,1\}$, and $P$ is the common law on exogenous assignments.

1. **Probability of sufficiency (Definition 8, Eq. (11)).** Define $\mathrm{PS}=P(Y_1=1\mid X=0,Y=0)$ when $P(X=0,Y=0)>0$; it is undefined otherwise.

2. **Experimental bounds for PNS (Section 4.2.2, Eq. (23)).** Without monotonicity or exogeneity, establish

$$
\max\{0,P(Y_1=1)-P(Y_0=1)\}\le \mathrm{PNS}\le \min\{P(Y_1=1),P(Y_0=0)\}.
$$

3. **Identification under monotonicity (Theorem 3, Eqs. (40)–(42)).** Assume $Y_0(u)\le Y_1(u)$ for every exogenous assignment $u$. Establish $\mathrm{PNS}=P(Y_1=1)-P(Y_0=1)$, $\mathrm{PN}=(P(Y=1)-P(Y_0=1))/P(X=1,Y=1)$ when $P(X=1,Y=1)>0$, and $\mathrm{PS}=(P(Y_1=1)-P(Y=1))/P(X=0,Y=0)$ when $P(X=0,Y=0)>0$.

4. **Combined-data bounds without monotonicity (Section 4.2.3, Eqs. (25)–(26)).** When $P(X=1,Y=1)>0$, establish

$$
\max\left\{0,\frac{P(Y=1)-P(Y_0=1)}{P(X=1,Y=1)}\right\}\le\mathrm{PN}\le\min\left\{1,\frac{P(Y_0=0)-P(X=0,Y=0)}{P(X=1,Y=1)}\right\}.
$$

When $P(X=0,Y=0)>0$, establish

$$
\max\left\{0,\frac{P(Y_1=1)-P(Y=1)}{P(X=0,Y=0)}\right\}\le\mathrm{PS}\le\min\left\{1,\frac{P(Y_1=1)-P(X=1,Y=1)}{P(X=0,Y=0)}\right\}.
$$

## Related topics

- [The probability of necessity under monotonicity](structural-causal-models-and-counterfactuals/cf-prob-necessity.md)

## Depends on

- [Finite recursive structural causal model](finite-recursive-structural-causal-model.md)
- [Probability of necessity](probability-of-necessity.md)
- [Probability of necessity and sufficiency](probability-of-necessity-and-sufficiency.md)

## Proof depends on

- [Factual–counterfactual consistency](factual-counterfactual-consistency.md)

## Sources

- J. Tian and J. Pearl, *Probabilities of causation: bounds and identification*, Annals of Mathematics and Artificial Intelligence 28 (2000) 287–313 (technical report R-271-A): Definition 9, the bounds of Section 4.2 (Eqs. (24)–(26) for combined data) and Theorem 3 (identification under monotonicity, Eqs. (40)–(42)). <https://ftp.cs.ucla.edu/pub/stat_ser/R271-A.pdf>
