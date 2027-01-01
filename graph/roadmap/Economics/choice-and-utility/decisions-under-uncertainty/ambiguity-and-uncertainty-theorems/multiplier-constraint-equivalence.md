# Hansen–Sargent multiplier and constraint robust control equivalence

Penalizing model misspecification by relative entropy is linked to constraining it by an entropy budget: a saddle point of the multiplier game remains a saddle point of the constraint game at its matched budget. The penalized worst case is an exponential tilt and its value is a log-exponential certainty equivalent.

**Setting.** Let $(\Omega,\mathcal{F},P)$ be a probability space and $u:\Omega\to\mathbb{R}$ bounded measurable. For a probability $Q$ let $R(Q\|P)=\int\log\frac{dQ}{dP}\,dQ$ if $Q\ll P$ and $+\infty$ otherwise. Fix $\theta>0$. For a set $D$ of decisions with bounded payoffs $u_d$, the multiplier game is $\max_{d\in D}\min_Q\{\mathbb{E}_Q u_d+\theta R(Q\|P)\}$ and the constraint game with budget $\eta\ge0$ is $\max_{d\in D}\min_{Q:R(Q\|P)\le\eta}\mathbb{E}_Q u_d$.

**Theorem (Hansen and Sargent 2001; Hansen, Sargent, Turmuhambetova and Williams 2006).** (a) The multiplier problem has the unique minimizer $dQ_\theta/dP=e^{-u/\theta}/\mathbb{E}_P e^{-u/\theta}$ and

$$
\min_Q\bigl\{\mathbb{E}_Q u+\theta R(Q\|P)\bigr\}=-\theta\log\mathbb{E}_P\,e^{-u/\theta}.
$$

(b) With $\eta=R(Q_\theta\|P)$, $Q_\theta$ also solves $\min\{\mathbb{E}_Q u:R(Q\|P)\le\eta\}$. (c) If $(d^{*},Q^{*})$ is a saddle point of the multiplier game, then with $\eta=R(Q^{*}\|P)$ it is a saddle point of the constraint game, so both yield the decision rule $d^{*}$.

**Remark.** For (b) and (c): if $R(Q\|P)\le\eta$ then $\mathbb{E}_Q u\ge\mathbb{E}_{Q^{*}}u+\theta(R(Q^{*}\|P)-R(Q\|P))\ge\mathbb{E}_{Q^{*}}u$, and $d^{*}$ maximizes $\mathbb{E}_{Q^{*}}u_d$ since the entropy term does not depend on $d$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Hansen, Sargent, Turmuhambetova and Williams (2006), Robust control and model misspecification, Journal of Economic Theory 128](https://doi.org/10.1016/j.jet.2004.12.006)
- [Hansen and Sargent (2001), Robust Control and Model Uncertainty, American Economic Review 91](https://doi.org/10.1257/aer.91.2.60)
