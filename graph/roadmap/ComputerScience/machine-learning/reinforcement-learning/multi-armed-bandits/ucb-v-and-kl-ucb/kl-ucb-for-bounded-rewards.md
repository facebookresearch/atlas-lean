# kl-UCB for bounded rewards

Let $K \ge 2$ arms have reward distributions over $[0, 1]$, and let

$$
d_{\mathrm{BER}}(\mu, \mu') = \mu \log \frac{\mu}{\mu'} + (1 - \mu) \log \frac{1 - \mu}{1 - \mu'}
$$

be the Kullback–Leibler divergence between Bernoulli distributions, the
[binary relative entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md), extended by continuity to $[0, 1]^2$ with values in $[0, +\infty]$. After
round $t$, let $N_a(t)$ be the number of times arm $a$ is pulled in the rounds $1, \dots, t$ and, when $N_a(t) \ge 1$,
$\hat\mu_a(t) = \frac{1}{N_a(t)} \sum_{s=1}^t Y_s \mathbb{1}\{A_s = a\}$ the empirical mean of its rewards, where $A_s$ is
the arm pulled and $Y_s$ the reward received in round $s$. Given a horizon $T \ge K$ and a nondecreasing function
$f : \mathbb{N} \to [0, +\infty)$, the kl-UCB algorithm with the divergence $d_{\mathrm{BER}}$ pulls each arm of
$\{1, \dots, K\}$ once and then, for $t = K, \dots, T - 1$, computes for each arm $a$

$$
U_a(t) = \sup\Big\{\mu \in [0, 1] : d_{\mathrm{BER}}\big(\hat\mu_a(t), \mu\big) \le \frac{f(t)}{N_a(t)}\Big\}
$$

and picks an arm $A_{t+1} \in \arg\max_{a \in \{1, \dots, K\}} U_a(t)$; the source fixes no rule among arms with equal
indices.

## Depends on

- [Binary relative entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [History of a bandit interaction](../canonical-bandit-model/history.md)
- [Policy for a stochastic bandit](../canonical-bandit-model/policy.md)
- [Pull count of an arm](../canonical-bandit-model/pull-count.md)

## Proof depends on

None. This page is a definition.

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, "Kullback–Leibler upper confidence bounds for optimal sequential allocation", *The Annals of Statistics* 41(3) (2013), 1516–1541; the version read is arXiv:1210.1136v4, the journal's text with its own pagination, whose pages are used here, <https://arxiv.org/abs/1210.1136v4>: Section 2, the arms, $N_a(T)$ and the empirical means (pp. 5–6), Section 4, the extension of the divergence by continuity (p. 12), Section 4.1, Eq. (12) and Algorithm 2 (p. 13), and Section 6.1, the kl-UCB algorithm for distributions over $[0, 1]$ with the divergence $d_{\mathrm{BER}}$ (pp. 16–17). Algorithm 2 takes $f$ with real values; with nonnegative values, as here and in its Corollary 1, the set defining $U_a(t)$ contains $\hat\mu_a(t)$, so the supremum is over a nonempty set, and the source notes that it is achieved (p. 13). Algorithm 2 pulls each of the $K$ arms once before its loop over $t = K, \dots, T - 1$, so its horizon is at least $K$; this page states that.
