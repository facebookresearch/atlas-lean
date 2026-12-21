# Pull-count bound for kl-UCB with bounded rewards

Take a bandit with $K \ge 2$ arms whose rewards are bounded in $[0, 1]$: arm $a$ has a reward distribution over
$[0, 1]$ with mean $\mu_a$, and $\mu^\star = \max_a \mu_a$. Run [kl-UCB with the divergence $d_{\mathrm{BER}}$](kl-ucb-for-bounded-rewards.md)
with $f(t) = \log(t) + 3 \log\log(t)$ for $t \ge 3$ and $f(1) = f(2) = f(3)$, and let $N_a(T)$ be the number of times arm
$a$ is pulled in the rounds $1, \dots, T$. Suppose that $\mu^\star < 1$. Then for every suboptimal arm $a$ with
$\mu_a > 0$ and every horizon $T \ge \max\{K, 3\}$,

$$
\begin{aligned}
\mathbb{E}[N_a(T)] \le{} & \frac{\log(T)}{d_{\mathrm{BER}}(\mu_a, \mu^\star)}
  + \frac{\sqrt{2\pi}\, \log\big(\mu^\star(1 - \mu_a)/(\mu_a(1 - \mu^\star))\big)}{\big(d_{\mathrm{BER}}(\mu_a, \mu^\star)\big)^{3/2}}
    \sqrt{\log(T) + 3 \log(\log(T))} \\
& + \Big(4e + \frac{3}{d_{\mathrm{BER}}(\mu_a, \mu^\star)}\Big) \log(\log(T))
  + \frac{2 \big(\log\big(\mu^\star(1 - \mu_a)/(\mu_a(1 - \mu^\star))\big)\big)^2}{\big(d_{\mathrm{BER}}(\mu_a, \mu^\star)\big)^2} + 6.
\end{aligned}
$$

## Depends on

- [kl-UCB for bounded rewards](kl-ucb-for-bounded-rewards.md)
- [Binary relative entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Stochastic k-armed bandit](../canonical-bandit-model/stochastic-bandit.md)
- [Mean of an arm](../canonical-bandit-model/mean.md)
- [Largest mean of a bandit](../canonical-bandit-model/max-mean.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)
- [Stochastic k-armed bandits: canonical history law](../stochastic-k-armed-bandits-canonical-history-law-and-regret.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Moment generating function of a law on [0, 1] below that of the Bernoulli law](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/moment-generating-function-below-the-bernoulli-one.md)

## Expansion

Section 6.1 of the source (pp. 16–17) obtains Corollary 1 by running the proof of its Theorem 1 again with the
divergence $d_{\mathrm{BER}}$ and the domination of Lemma 1, which has a page. A good expansion links pages for the steps
of that proof: the bound (10) of the journal text, and the appendices of the source's supplemental article, read in
arXiv:1210.1136v3, whose appendices carry the supplement's own page numbers, used here for them:

- the bound (10) of Section 3.1 (pp. 9–10), which bounds $\mathbb{E}[N_a(T)]$ by $f(T)/K_{\inf}(\nu_a, \mu^\star) + 2$
  plus two sums, of the probabilities that an optimal arm's index is at most $\mu^\star$ and of the probabilities
  that the empirical distribution of arm $a$ after $n$ pulls lies in the set the index compares it with, both left to
  each setting;
- the bound on the first sum (Appendix A.1, pp. 1–3), from a tail bound for the average of a random number of
  rewards, Lemma 2 (Appendix A.1.1, p. 2), a consequence of the general deviation bound of Lemma 11
  (Appendix C.4, pp. 26–27);
- the bound on the second sum (Appendix A.2, pp. 3–7), with the lower bound on the divergence of Lemma 3
  (Appendix A.2.1, p. 7);
- their combination (Appendix A.3, p. 8).

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, "Kullback–Leibler upper confidence bounds for optimal sequential allocation", *The Annals of Statistics* 41(3) (2013), 1516–1541; the version read is arXiv:1210.1136v4, the journal's text with its own pagination, whose pages are used here, <https://arxiv.org/abs/1210.1136v4>: Section 2, the arms and $N_a(T)$ (pp. 5–6), and Section 6.1, Lemma 1 and Corollary 1 (p. 17). Corollary 1 is stated for every suboptimal arm; the page assumes $\mu_a > 0$ and $\mu^\star < 1$. Corollary 1 states $T \ge 3$; the page states $T \ge \max\{K, 3\}$ (Algorithm 2, p. 13).
