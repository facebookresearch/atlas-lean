# Breiman's strength-correlation bound and convergence of random forests

Random forests do not overfit as trees are added: away from zero margins their error converges almost surely, and its limit is bounded by the weighted mean correlation of the trees times a function of their strength.

**Theorem (Breiman).** Let $h(x,\Theta_k)$, $k\ge1$, be classifiers into $\{1,\dots,J\}$ built from i.i.d. random vectors $\Theta_k$ (independent of the training data, which is held fixed, and of the test pair $(X,Y)$), and define the margin function

$$
mr(X,Y)=\mathbb P_\Theta\big(h(X,\Theta)=Y\big)-\max_{j\ne Y}\mathbb P_\Theta\big(h(X,\Theta)=j\big).
$$

1. Let $PE_K=\mathbb P_{X,Y}\big(\frac1K\sum_k\mathbf 1\{h(X,\Theta_k)=Y\}\le\max_{j\ne Y}\frac1K\sum_k\mathbf 1\{h(X,\Theta_k)=j\}\big)$, counting vote ties as errors. Almost surely in $\Theta_1,\Theta_2,\dots$,

$$
\mathbb P_{X,Y}(mr(X,Y)<0)\le\liminf_{K}PE_K\le\limsup_{K}PE_K\le\mathbb P_{X,Y}(mr(X,Y)\le0);
$$

in particular, if $\mathbb P_{X,Y}(mr(X,Y)=0)=0$ then $PE_K\to PE^*:=\mathbb P_{X,Y}(mr(X,Y)<0)$.
2. Let $\hat j(X,Y)$ be a maximizer of $\mathbb P_\Theta(h(X,\Theta)=j)$ over $j\ne Y$ (ties broken by a fixed rule), $\operatorname{rmg}(\Theta,X,Y)=\mathbf 1\{h(X,\Theta)=Y\}-\mathbf 1\{h(X,\Theta)=\hat j(X,Y)\}$, $s=\mathbb E_{X,Y}\,mr(X,Y)$ (the strength, assumed positive), $\operatorname{sd}(\Theta)$ the standard deviation of $\operatorname{rmg}(\Theta,\cdot)$ over $(X,Y)$, and

$$
\bar\rho=\frac{\mathbb E_{\Theta,\Theta'}\big[\rho(\Theta,\Theta')\operatorname{sd}(\Theta)\operatorname{sd}(\Theta')\big]}{\mathbb E_{\Theta,\Theta'}\big[\operatorname{sd}(\Theta)\operatorname{sd}(\Theta')\big]}
$$

the weighted mean correlation, for independent copies $\Theta,\Theta'$, with $\rho(\Theta,\Theta')$ the correlation of the raw margins (set to $0$ when a standard deviation vanishes) and $\bar\rho:=0$ if the denominator is $0$. Then $\mathbb P_{X,Y}(mr(X,Y)<0)\le\bar\rho\,(1-s^2)/s^2$.

## Expansion

Part 1: by the strong law of large numbers, for each fixed $(x,y)$ the vote frequencies converge almost surely to $\mathbb P_\Theta(h(x,\Theta)=j)$; on $\{mr<0\}$ the vote eventually errs and on $\{mr>0\}$ it eventually does not, while on $\{mr=0\}$ it can oscillate. Fubini and Fatou's lemma give the liminf and limsup bounds. Part 2: Chebyshev gives $\mathbb P(mr<0)\le\operatorname{Var}(mr)/s^2$; writing $mr=\mathbb E_\Theta\operatorname{rmg}$, $\operatorname{Var}(mr)=\mathbb E_{\Theta,\Theta'}[\rho\operatorname{sd}(\Theta)\operatorname{sd}(\Theta')]=\bar\rho\,(\mathbb E_\Theta\operatorname{sd}(\Theta))^2\le\bar\rho\,\mathbb E_\Theta\operatorname{sd}(\Theta)^2$, and $\mathbb E_\Theta\operatorname{sd}(\Theta)^2\le1-s^2$.

## Depends on

- [Information gain of a split](../../supervised-learning/information-gain-in-decision-trees/info-gain.md)

## Proof depends on

- [Information gain of a split](../../supervised-learning/information-gain-in-decision-trees/info-gain.md)

## Sources

- L. Breiman, *Random forests*, Machine Learning 45(1) (2001), Sections 1–2 (convergence of the generalization error and the strength–correlation bound). <https://doi.org/10.1023/A:1010933404324>
