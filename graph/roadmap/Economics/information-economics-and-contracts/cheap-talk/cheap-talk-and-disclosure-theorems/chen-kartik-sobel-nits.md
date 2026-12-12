# Chen–Kartik–Sobel NITS equilibrium selection

The no-incentive-to-separate criterion always admits an equilibrium in Crawford–Sobel games and, under a standard monotonicity condition, singles out the most informative partition equilibrium.

**Setting.** A Crawford–Sobel game: $\theta\in[0,1]$ with positive continuous density $f$; $U^S(a,\theta)$ and $U^R(a,\theta)$ twice differentiable, strictly concave in $a$, with $U_{12}>0$, and $a^S(\theta)>a^R(\theta)$ for all $\theta$. Let $\bar a(\underline\theta,\overline\theta)$ maximize $\int_{\underline\theta}^{\overline\theta}U^R(a,\theta)f(\theta)\,d\theta$.

**Definition (NITS).** An equilibrium satisfies NITS if the lowest type weakly prefers its equilibrium action $a^*(0)$ to the action it would get by credibly revealing itself:

$$
U^S(a^*(0),0)\ge U^S(a^R(0),0).
$$

**Theorem (Chen, Kartik and Sobel 2008).** An equilibrium satisfying NITS exists. If condition (M) holds, namely two solutions of the arbitrage equation

$$
U^S(\bar a(\theta_{i-1},\theta_i),\theta_i)=U^S(\bar a(\theta_i,\theta_{i+1}),\theta_i),\qquad \theta_0=0,
$$

with $\theta_1<\theta_1'$ satisfy $\theta_i<\theta_i'$ for all $i$, then the only partition equilibrium satisfying NITS is the one with the maximal number of steps.

## Expansion

- Existence: start from the maximal-step forward solution and use continuity of the arbitrage map in $\theta_1$.
- Show that an equilibrium with fewer than the maximal steps has a lowest boundary at which type $0$ strictly prefers $a^R(0)$.
- Under (M), ordering of solutions forces the NITS inequality to fail for every non-maximal partition.

## Depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Proof depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Sources

- [Chen, Y., Kartik, N. and Sobel, J. (2008). Selecting Cheap-Talk Equilibria. Econometrica 76, 117–136](https://doi.org/10.1111/j.0012-9682.2008.00819.x)
