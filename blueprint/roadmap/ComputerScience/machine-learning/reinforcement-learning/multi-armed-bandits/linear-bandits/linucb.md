# The LinUCB policy

Let $d$ be a natural number and $n \ge 1$ an integer, let $\lambda \ge 0$, let $\beta_1, \dots, \beta_n$ be real numbers with
$1 \le \beta_1 \le \beta_2 \le \dots \le \beta_n$, and let $\mathcal{A}_1, \dots, \mathcal{A}_n \subseteq \mathbb{R}^d$. For
actions $a_1, \dots, a_n \in \mathbb{R}^d$ and rewards $x_1, \dots, x_n \in \mathbb{R}$, let, for $0 \le t \le n$,

$$V_t = \lambda I + \sum_{s=1}^t a_s a_s^{\mathsf T},$$

the [Gram matrix](elliptical-gram.md) of the first $t$ actions, from $V_0 = \lambda I$, and, when $V_t$ is invertible,
let $\hat\theta_t = V_t^{-1} \sum_{s=1}^t x_s a_s$ be the regularized least-squares estimate. For $1 \le t \le n$ with
$V_{t-1}$ invertible, let

$$E_t = \big\{\theta \in \mathbb{R}^d : (\theta - \hat\theta_{t-1})^{\mathsf T} V_{t-1} (\theta - \hat\theta_{t-1}) \le
\beta_t\big\}.$$

For each $1 \le t \le n$, let $C_t$ map each sequence $(a_1, x_1, \dots, a_{t-1}, x_{t-1})$ of $t - 1$ actions and
rewards to a closed subset of $\mathbb{R}^d$, the confidence set of round $t$. The actions *follow LinUCB with the
confidence sets* $C_1, \dots, C_n$ when, for every $1 \le t \le n$, the matrix $V_{t-1}$ is invertible, the set
$C_t(a_1, x_1, \dots, a_{t-1}, x_{t-1})$ is a nonempty subset of $E_t$, and

$$a_t \in \operatorname*{argmax}_{a \in \mathcal{A}_t} \mathrm{UCB}_t(a), \qquad \text{where }
\mathrm{UCB}_t(a) = \max_{\theta \in C_t(a_1, x_1, \dots, a_{t-1}, x_{t-1})} \langle \theta, a \rangle:$$

$a_t \in \mathcal{A}_t$ and $\mathrm{UCB}_t(a) \le \mathrm{UCB}_t(a_t)$ for every $a \in \mathcal{A}_t$.

## Remarks

- *The source.* Section 19.2 of the source constructs "a confidence set $C_t \subseteq \mathbb{R}^d$ based on
  $(A_1, X_1, \dots, A_{t-1}, X_{t-1})$" (p. 241), and assumes "that the confidence set $C_t$ is closed and
  satisfies" $C_t \subseteq E_t$, "where $(\beta_t)_t$ is an increasing sequence of constants with $\beta_1 \ge 1$"
  (Eq. (19.7), p. 242). LinUCB then selects $A_t = \operatorname{argmax}_{a \in \mathcal{A}_t} \mathrm{UCB}_t(a)$, where
  $\mathrm{UCB}_t(a) = \max_{\theta \in C_t} \langle \theta, a \rangle$ (Eqs. (19.2) and (19.3), p. 241).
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

## Depends on

- [Gram matrix of the actions](elliptical-gram.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 19.2,
  the stochastic linear bandit (p. 240), Eqs. (19.2) and (19.3) (p. 241), Eqs. (19.4)–(19.7) (p. 242), Section 19.3.1,
  Eq. (19.13) (p. 245), and Section 20.1 on $\lambda > 0$ (p. 256).
  <https://tor-lattimore.com/downloads/book/book.pdf>
