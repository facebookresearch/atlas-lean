# Uniqueness of the Riley least-cost separating outcome under the Intuitive Criterion

In the two-type Spence signaling game, the unique perfect Bayesian equilibrium outcome surviving the Cho–Kreps Intuitive Criterion is the Riley least-cost separating allocation where the low type chooses zero education and the high type chooses the minimal separating threshold $\underline{e}$.

Consider a two-type [Spence job-market signaling game](spence-job-market-signaling-game.md) with $\theta_L < \theta_H$, $p \in (0, 1)$, and minimal separating threshold $\underline{e} > 0$ solving $c(\underline{e}, \theta_L) = \theta_H - \theta_L$.

**Theorem (Uniqueness of the Riley least-cost separating outcome).** A [perfect Bayesian equilibrium](perfect-bayesian-equilibrium-of-signaling-game.md) of the two-type Spence signaling game satisfies the [Intuitive Criterion](cho-kreps-intuitive-criterion.md) if and only if its equilibrium path is the **Riley least-cost separating outcome**:

$$
e^*(\theta_L) = 0, \quad w^*(0) = \theta_L, \qquad e^*(\theta_H) = \underline{e}, \quad w^*(\underline{e}) = \theta_H.
$$

**Proof sketch.** By the [pooling-elimination theorem](intuitive-criterion-eliminates-pooling-equilibria.md), no pooling PBE survives. For any inefficient separating PBE with $e_H \in (\underline{e}, \bar{e}]$, pick any $e' \in (\underline{e}, e_H)$: then $\theta_H - c(e', \theta_L) < \theta_L = u^*(\theta_L)$, so $\theta_L \in J(e')$, while $\theta_H - c(e', \theta_H) > u^*(\theta_H)$, so $\theta_H$ strictly gains when recognized as $\theta_H$ at $e'$, eliminating all $e_H > \underline{e}$. Conversely, at the Riley outcome $e_H = \underline{e}$, every $e' < \underline{e}$ satisfies $\theta_H - c(e', \theta_L) > \theta_L = u^*(\theta_L)$ (so $\theta_L \notin J(e')$, leaving $\min_{\Theta \setminus J(e')} \theta = \theta_L$), while every $e' > \underline{e}$ strictly lowers $\theta_H$'s payoff even at wage $\theta_H$; hence no deviating pair $(e', \theta')$ exists.

## Depends on

- [Spence job-market signaling game](spence-job-market-signaling-game.md)
- [Perfect Bayesian equilibrium of the two-type Spence signaling game](perfect-bayesian-equilibrium-of-signaling-game.md)
- [Cho–Kreps Intuitive Criterion for signaling games](cho-kreps-intuitive-criterion.md)

## Proof depends on

- [The Intuitive Criterion eliminates all pooling equilibria in Spence signaling](intuitive-criterion-eliminates-pooling-equilibria.md)
- [Separating and pooling equilibria in the Spence signaling game](separating-and-pooling-equilibria-in-spence-signaling.md)

## Sources

- Mark Dean, "Costly Signalling", G5212: Game Theory, Columbia University, Spring 2017, [G5212 Spring 2017 Lecture Slides](http://www.columbia.edu/~md3405/GT_Info_Signal_2_17.pdf), pp. 3–6 (general convex single-crossing cost $C(e, \theta)$) and pp. 37, 40–43 (elimination of separating equilibria with $e_H > \underline{e}$ and unique survival of the minimum-cost separating equilibrium).
- Wing Suen, "Signaling Model", Lecture 15 (April 2022), University of Hong Kong, [Lecture 15: Signaling](https://www4.fbe.hku.hk/~wsuen/teaching/uncertainty/lecture-15.pdf), pp. 5–8 (general single-crossing cost $C(e, \theta)$) and pp. 16–17, 20–21 (elimination of excessive separating signals and uniqueness of the least-cost separating equilibrium with $e_L^* = 0$ and binding low-type IC).
- Andreu Mas-Colell, Michael D. Whinston, and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, ISBN 978-0-19-507340-9, Section 13.C (pp. 458–460, uniqueness of the Riley separating outcome for unproductive education).
- In-Koo Cho and David M. Kreps, "Signaling Games and Stable Equilibria", *The Quarterly Journal of Economics* 102(2):179–221, 1987, [doi:10.2307/1885060](https://doi.org/10.2307/1885060), Section IV.3 (p. 202, Intuitive Criterion) and Section V (pp. 208–214, parallel uniqueness argument in the related productive-education model).
