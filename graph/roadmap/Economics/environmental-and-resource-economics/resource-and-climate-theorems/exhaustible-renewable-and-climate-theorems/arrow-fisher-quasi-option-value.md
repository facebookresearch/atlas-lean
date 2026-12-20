# Arrow-Fisher irreversibility and quasi-option value

When development of a natural area is irreversible and information about future benefits arrives before the second decision, optimal first-period development is no larger than under the certainty-equivalent problem, and the difference in value is a nonnegative quasi-option value.

**Setting.** A tract of measure one is developed in two periods: $d_1\in[0,1]$ in period 1 and $d_2\in[d_1,1]$ in period 2, so development is irreversible. Net benefit per developed unit is $b_1\in\mathbb{R}$ in period 1 and a random $\theta$ with $\mathbb{E}|\theta|<\infty$ in period 2. Under learning, $d_2$ is chosen after $\theta$ is observed, giving

$$
V_L(d_1)=b_1d_1+\mathbb{E}\left[\max_{d_2\in[d_1,1]}\theta d_2\right].
$$

The certainty-equivalent problem replaces $\theta$ by $\mathbb{E}\theta$, with value $V_{CE}(d_1)=b_1d_1+\max_{d_2\in[d_1,1]}d_2\,\mathbb{E}\theta$.

**Theorem (Arrow and Fisher 1974; Henry 1974).** Full first-period development is the unique optimum under learning iff $b_1+\mathbb{E}[\min(\theta,0)]>0$, and is the unique optimum without learning iff $b_1+\min(\mathbb{E}\theta,0)>0$. At equality every first-period development level is optimal; select zero when ties are broken toward preservation. Since

$$
\mathbb{E}[\min(\theta,0)]\le\min(\mathbb{E}\theta,0),
$$

whenever full development is optimal under learning it is optimal under certainty equivalence. With ties resolved toward preservation, $d_1^{L}\le d_1^{CE}$, and the learning value at fixed first-period development $d_1$ is $V_L(d_1)-V_{CE}(d_1)\ge0$. In particular it equals $(1-d_1)(\mathbb E[\max(\theta,0)]-\max(\mathbb E\theta,0))$. The separate quantity $V_L(d_1^{L})-V_L(d_1^{CE})\ge0$ is the regret from using the no-learning first-period decision when learning is available.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Arrow and Fisher (1974), Environmental Preservation, Uncertainty, and Irreversibility, Quarterly Journal of Economics 88, 312](https://doi.org/10.2307/1883074)
- Henry (1974), Investment decisions under uncertainty: the irreversibility effect, American Economic Review 64, 1006-1012.
