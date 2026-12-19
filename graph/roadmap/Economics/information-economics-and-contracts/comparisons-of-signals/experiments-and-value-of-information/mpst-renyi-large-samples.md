# Mu–Pomatto–Strack–Tamuz Blackwell dominance in large samples

Many independent repetitions of one experiment Blackwell dominate as many repetitions of another essentially exactly when the first has larger Rényi divergences of every order.

**Setting.** Two states. An experiment $P=(P_0,P_1)$ has mutually absolutely continuous signal laws with bounded log-likelihood ratio. Its Rényi divergences are

$$
R_t(P_i\,\|\,P_j)=\frac{1}{t-1}\log\int\Big(\frac{dP_i}{dP_j}\Big)^{t}dP_j,\qquad t\in(0,1)\cup(1,\infty),
$$

extended by continuity to $t=1$ (Kullback–Leibler) and to the limits $t\to0$ and $t\to\infty$.

**Theorem (Mu, Pomatto, Strack and Tamuz 2021).** For a generic pair of bounded experiments $P,Q$, meaning their log-likelihood ratios have distinct respective essential maxima and distinct respective essential minima, $P^{\otimes n}$ Blackwell dominates $Q^{\otimes n}$ for all sufficiently large $n$ if and only if $R_t(P_i\|P_j)>R_t(Q_i\|Q_j)$ for every $t>0$ and both orientations $(i,j)$. No strict condition is imposed at order zero. Conversely, if $P^{\otimes n}$ dominates $Q^{\otimes n}$ for some $n$, the weak inequalities hold, since Rényi divergences are additive over independent copies and monotone under garbling.

## Expansion

- Necessity: data processing for Rényi divergences and additivity give $nR_t(P)\ge nR_t(Q)$.
- Sufficiency: compare distributions of summed log-likelihood ratios through their cumulant generating functions, which are the Rényi divergences.
- A large-deviation and local limit argument yields a convex-order relation between the $n$-fold likelihood-ratio distributions, which is Blackwell dominance.

## Depends on

- [Signal on a finite state space](../signal.md)

## Proof depends on

- [Pomatto–Strack–Tamuz log-likelihood-ratio cost](pst-log-likelihood-cost.md)

## Sources

- [Mu, X., Pomatto, L., Strack, P. and Tamuz, O. (2021). From Blackwell Dominance in Large Samples to Rényi Divergences and Back Again. Econometrica 89](https://doi.org/10.3982/ecta17548)
