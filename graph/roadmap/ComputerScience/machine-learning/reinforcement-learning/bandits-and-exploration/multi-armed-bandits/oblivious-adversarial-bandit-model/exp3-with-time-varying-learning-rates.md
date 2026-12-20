# Exp3 with time-varying learning rates

Let $k \ge 1$ be a number of arms and let $(\eta_t)_{t \ge 1}$ be a non-increasing sequence of positive reals. Exp3 with
the learning rates $(\eta_t)$ is the [policy](policy.md) that, in round $t$ and at the history
$h = (a_1, r_1, \dots, a_{t-1}, r_{t-1})$ of the arms chosen and the rewards observed in the earlier rounds, chooses arm
$j$ with probability

$$
P_t(j \mid h) =
  \frac{\exp\big(-\eta_t \sum_{s < t} \hat Y_s(j)\big)}{\sum_{l=1}^{k} \exp\big(-\eta_t \sum_{s < t} \hat Y_s(l)\big)},
\qquad
\hat Y_s(j) = \frac{\mathbb{1}[a_s = j]\,(1 - r_s)}{P_s(j \mid a_1, r_1, \dots, a_{s-1}, r_{s-1})},
$$

where $\exp$ is the
[exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md).
This defines $P_t$ by recursion on $t$: $P_1$ is uniform, and every probability $P_s(j \mid \cdot)$ is positive, so the
estimates $\hat Y_s(j)$ are well defined. When the rewards lie in $[0, 1]$, $1 - r_s$ is the loss of the arm played in
round $s$ and $\hat Y_s(j)$ is its importance-weighted estimate for arm $j$.

## Depends on

- [Policy for an oblivious adversarial bandit](policy.md)
- [Power series of the exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

None.

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 3.1, the algorithm Exp3 with a non-increasing sequence of parameters $(\eta_t)$, p. 23, and the distributions it uses in round $t$ in the proof of Theorem 3.1, equation (3.9), p. 25, where round $t$ uses the rate $\eta_t$, as the definition above does; the source's description of the algorithm computes the distribution of round $t + 1$ from $\eta_t$, so that its round $t$ uses $\eta_{t-1}$. Losses are rewards subtracted from $1$ (Chapter 3, pp. 21–22).
