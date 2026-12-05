# The LinUCB policy

Let $d$ and $n$ be natural numbers, let $\lambda$ and $\beta_1, \dots, \beta_n$ be real numbers, and let
$\mathcal{A}_1, \dots, \mathcal{A}_n \subseteq \mathbb{R}^d$. For actions $a_1, \dots, a_n \in \mathbb{R}^d$ and rewards
$x_1, \dots, x_n \in \mathbb{R}$, let, for $0 \le t \le n$,

$$
V_t = \lambda I + \sum_{s=1}^t a_s a_s^{\mathsf T}, \qquad \hat\theta_t = V_t^{-1} \sum_{s=1}^t x_s a_s,
$$

the [Gram matrix](elliptical-gram.md) of the first $t$ actions, from $V_0 = \lambda I$, and a vector $\hat\theta_t$, where
$V_t^{-1}$ is the inverse of $V_t$, taken to be $0$ when $V_t$ is singular, and, for $1 \le t \le n$,

$$
E_t = \big\{\theta \in \mathbb{R}^d : (\theta - \hat\theta_{t-1})^{\mathsf T} V_{t-1} (\theta - \hat\theta_{t-1}) \le
\beta_t\big\}.
$$

For sets $C_1, \dots, C_n \subseteq \mathbb{R}^d$, the actions *follow LinUCB with the confidence sets* $C_1, \dots, C_n$
when, for every $t \le n$, the set $C_t$ is a nonempty subset of $E_t$, $a_t \in \mathcal{A}_t$, and

$$
\mathrm{UCB}_t(a) \le \mathrm{UCB}_t(a_t) \quad \text{for every } a \in \mathcal{A}_t, \qquad
\text{where } \mathrm{UCB}_t(a) = \sup_{\theta \in C_t} \langle \theta, a \rangle,
$$

the supremum in $\mathbb{R}$, taken to be $0$ when these values are unbounded above.

## Remarks

- *The source.* Section 19.2 of the source states: "The first step is to construct a confidence set
  $C_t \subseteq \mathbb{R}^d$ based on $(A_1, X_1, \dots, A_{t-1}, X_{t-1})$ that contains the unknown parameter vector
  $\theta^*$ with high probability. Leaving the details of how the confidence set is constructed aside for a moment, and
  assuming that the confidence set indeed contains $\theta^*$, for any given action $a \in \mathbb{R}^d$, let
  $\mathrm{UCB}_t(a) = \max_{\theta \in C_t} \langle \theta, a \rangle$ (19.2) be an upper bound on the mean pay-off
  $\langle \theta^*, a \rangle$ of $a$. The UCB algorithm that uses the confidence set $C_t$ at time $t$ then selects
  $A_t = \operatorname{argmax}_{a \in \mathcal{A}_t} \mathrm{UCB}_t(a)$. (19.3)" (p. 241). Its estimate is "$\hat\theta_t = V_t^{-1} \sum_{s=1}^t A_s X_s$, (19.5) where $(V_t)_t$ are
  $d \times d$ matrices given by $V_0 = \lambda I$ and $V_t = V_0 + \sum_{s=1}^t A_s A_s^\top$. (19.6)", and "we will
  simply assume that the confidence set $C_t$ is closed and satisfies $C_t \subseteq E_t = \{\theta \in \mathbb{R}^d :
  \lVert \theta - \hat\theta_{t-1} \rVert^2_{V_{t-1}} \le \beta_t\}$, (19.7) where $(\beta_t)_t$ is an increasing
  sequence of constants with $\beta_1 \ge 1$" (p. 242).
- *How the page extends it.* The page extends the rule of the source's Section 19.2, which takes $\lambda \ge 0$ with the
  Gram matrices $V_0, \dots, V_{n-1}$ invertible, real numbers $1 \le \beta_1 \le \dots \le \beta_n$, and closed
  confidence sets built from the earlier actions and rewards, so that each $\mathrm{UCB}_t(a)$ is a maximum. Here
  $\lambda$, the $\beta_t$ and the sets $C_t$ are arbitrary, and the two conventions make the definition total; for
  $\lambda > 0$, $1 \le \beta_1 \le \dots \le \beta_n$ and such confidence sets, it is the source's rule. For
  $\lambda \ge 0$ and $V_t$ invertible, $\hat\theta_t$ is the source's regularized least-squares estimate, the minimizer
  in its Eq. (19.4), which its Eq. (19.5) gives as $V_t^{-1} \sum_{s=1}^t x_s a_s$.
- *The penalty.* The source defines the estimate by regularized least squares (Eq. (19.4)), "where $\lambda \ge 0$ is
  called the penalty factor. Choosing $\lambda > 0$ helps because it ensures that the loss function has a unique
  minimiser even when $A_1, \dots, A_t$ do not span $\mathbb{R}^d$, which simplifies the math" (p. 242). Its example
  with $\lambda = 0$ is "the case when $\eta_s \sim N(0, \sigma^2)$, $A_1, \dots, A_{t-1}$ are deterministic and span
  $\mathbb{R}^d$ so that we can take $\lambda = 0$" (p. 242). For its confidence bounds, "we assume that
  $\lambda > 0$" (Section 20.1, p. 256).
- *In a stochastic linear bandit.* The source states the rule for the actions and rewards of a
  [stochastic linear bandit](stochastic-linear-bandit.md) (Section 19.2, pp. 240–241).
- *Ellipsoids.* "Assume that $C_t = E_t$ is the ellipsoid given in Eq. (19.7) and $\mathcal{A}_t$ is a small finite
  set. Then the action $A_t$ from Eq. (19.12) can be found using
  $A_t = \operatorname{argmax}_{a \in \mathcal{A}_t} \langle \hat\theta_{t-1}, a \rangle + \sqrt{\beta_t}
  \lVert a \rVert_{V_{t-1}^{-1}}$" (Eq. (19.13), Section 19.3.1, p. 245).
- *Numbering.* The rounds are numbered from $1$, as in the source. The [Gram matrix](elliptical-gram.md) page numbers
  the actions from $0$: its $V_t$, with initial matrix $\lambda I$, for the actions $a_1, a_2, \dots$ numbered from
  $0$, is the $V_t$ above.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 19.2,
  the stochastic linear bandit (p. 240), Eqs. (19.2) and (19.3) (p. 241), Eqs. (19.4)–(19.7) (p. 242), Section 19.3.1,
  Eq. (19.13) (p. 245), and Section 20.1 on $\lambda > 0$ (p. 256).
  <https://tor-lattimore.com/downloads/book/book.pdf>
