# Kaariainen lower bound for agnostic active learning

In the agnostic setting active learning cannot be exponentially better than passive in general: for a nontrivial class and optimal error $\nu$, reaching error $\nu + \varepsilon$ requires $\Omega(\nu^2/\varepsilon^2)$ label requests.

Let $C$ contain classifiers $h_1, h_2$ and points $x_0, x_1$ with $h_1(x_0) \ne h_2(x_0)$ and $h_1(x_1) = h_2(x_1)$. An active learner draws unlabeled points from $P_X$ and may request the label of any drawn point; each request returns a fresh label drawn independently from $P(Y \mid X)$, and the learner finally outputs a classifier $\hat h : X \to \{0,1\}$ (possibly chosen at random, but itself a deterministic binary function). For a distribution $P$ on $X \times \{0,1\}$ let $\nu(P) = \inf_{h \in C}P(h(X) \ne Y)$.

**Theorem (Kaariainen).** Let $\nu \in (0, 1/4]$ and $\varepsilon \in (0, \nu]$. If an active learner outputs, for every $P$ with $\nu(P) = \nu$, a classifier of error at most $\nu + \varepsilon$ with probability at least $3/4$, then on some such $P$ (supported on $\{x_0, x_1\}$) its expected number of label requests is at least

$$
\frac{(\nu + \varepsilon)^{2}}{8\varepsilon^{2}} \ge \frac{\nu^{2}}{8\varepsilon^{2}} .
$$

## Expansion

Put $p = 2(\nu + \varepsilon) \le 1$, $P_X(x_0) = p$, $P_X(x_1) = 1 - p$, label $x_1$ deterministically by $h_1(x_1)$, and at $x_0$ let the label equal $h_1(x_0)$ with probability $1/2 + b$ in world $A$ and $1/2 - b$ in world $B$, where $b = \varepsilon/p \le 1/4$. In both worlds $\nu(P) = p(1/2 - b) = \nu$, and predicting the wrong label at $x_0$ costs error $p(1/2 + b) = \nu + 2\varepsilon > \nu + \varepsilon$; so a successful learner yields a test with error at most $1/4$ in both worlds, forcing total variation at least $1/2$ and, by Pinsker's inequality, Kullback-Leibler divergence at least $1/2$ between the observation laws. Labels at $x_1$ and unlabeled draws carry no information, and by the stopped (Wald) identity the divergence equals $\mathbb{E}_A[N_{x_0}]\cdot\mathrm{KL}(\mathrm{Ber}(1/2+b)\,\|\,\mathrm{Ber}(1/2-b)) \le 16b^2\,\mathbb{E}_A[N_{x_0}]$, giving $\mathbb{E}_A[N] \ge 1/(32b^2) = (\nu+\varepsilon)^2/(8\varepsilon^2)$. A good expansion adds a page for the stopped Kullback-Leibler identity.

## Depends on

- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Csiszár–Kullback–Pinsker inequality for strictly positive distributions](../../../../../InformationTheory/information-inequalities/csiszar-kullback-pinsker.md)

## Sources

- Matti Kaariainen, *Active learning in the non-realizable case*, Algorithmic Learning Theory (ALT 2006), LNCS 4264 (2006), main lower-bound theorem (Section 3). <https://doi.org/10.1007/11894841_9>
