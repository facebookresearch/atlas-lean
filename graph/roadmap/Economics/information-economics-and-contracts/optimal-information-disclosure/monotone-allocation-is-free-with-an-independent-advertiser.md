# Monotone allocation is free when the advertiser's profit and value are aligned

A prospect is owned by an Advertiser and has type $(\theta, \rho)$ drawn from a finite set $\Theta \times R \subset \mathbb{R}^2$, where $\theta$ is the Advertiser's profit if the prospect is accepted, privately known to him, and $\rho$ is a relevance parameter observed by the Advertiser and the Sender; the Receiver's value is $v(\theta, \rho) \in [0, 1]$. For each $\rho$, let $h(\cdot \mid \rho)$ and $H(\cdot \mid \rho)$ be the conditional probability and distribution function of $\theta$, and define the Sender's *virtual profit*

$$
\pi(\theta, \rho) = \theta - (\theta' - \theta) \frac{1 - H(\theta \mid \rho)}{h(\theta \mid \rho)} ,
$$

where $\theta'$ is the type in $\Theta$ immediately above $\theta$ ($\theta' = \theta$ for the largest type). Treat each type with positive probability as a prospect of [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md) with profit $\pi(\theta, \rho)$ and value $v(\theta, \rho)$, and say a disclosure rule $\sigma$ satisfies *monotonicity* if, for every $\rho$, the acceptance probability $\sum_s \sigma_s(\theta, \rho)\, \mathbb{E}[v \mid s]$ is nondecreasing in $\theta$.

Suppose that, for every $\rho$, $\pi(\theta, \rho)$ is increasing in $\theta$ and $v(\theta, \rho)$ is nondecreasing in $\theta$. If $\sigma$ is a profit-maximizing disclosure rule for these prospects, then merging signals of $\sigma$ yields a profit-maximizing rule that satisfies monotonicity. In particular, if a profit-maximizing rule exists, adding the monotonicity constraint does not lower the Sender's maximal payoff.

## Proof sketch

Two signals whose posterior payoffs are ordered and unordered agree in one coordinate, so merging them leaves the Sender's payoff unchanged, by [the merging identity](merging-two-signals-changes-the-senders-payoff.md). Merging such pairs repeatedly, which ends because the number of signals falls, gives a profit-maximizing rule $\sigma^*$ whose signals have pairwise strictly ordered posterior payoffs, by [the ordering of signals](profit-maximizing-disclosure-sends-ordered-signals.md). If monotonicity failed for $\sigma^*$, there would be $\rho$, types $\theta_1 < \theta_2$ and signals $s_1, s_2$ with $\sigma^*_{s_1}(\theta_1, \rho), \sigma^*_{s_2}(\theta_2, \rho) > 0$ and $\mathbb{E}[v \mid s_1] > \mathbb{E}[v \mid s_2]$, hence, by strict ordering, $\mathbb{E}[\pi \mid s_1] > \mathbb{E}[\pi \mid s_2]$. The payoffs of $(\theta_2, \rho)$ dominate those of $(\theta_1, \rho)$, so by [monotonicity of profit-maximizing disclosure](profit-maximizing-disclosure-is-monotone.md) either the posterior of $s_2$ dominates that of $s_1$, which is false, or merging $s_1$ and $s_2$ is optimal, which the merging identity rules out because they are strictly ordered.

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)

## Proof depends on

- [Merging two signals changes the sender's payoff by a product of differences](merging-two-signals-changes-the-senders-payoff.md)
- [Profit-maximizing disclosure sends ordered signals](profit-maximizing-disclosure-sends-ordered-signals.md)
- [Profit-maximizing disclosure is monotone](profit-maximizing-disclosure-is-monotone.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section VII, the virtual profit (13), the monotonicity constraint (M), Conditions 1 and 2, and Lemma 9 with its proof. The source derives from the Advertiser's participation and incentive constraints that the Sender's revenue equals the expected virtual profit (12) and that the allocation must satisfy (M); this page takes that reduction as the source's and states the result for the reduced problem. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
