# Regret of LinUCB when the confidence sets contain the parameter

Let $d \ge 1$ and $n \ge 1$ be integers, let $\lambda > 0$, $L \ge 0$ and $\theta^* \in \mathbb{R}^d$, and let
$\mathcal{A}_1, \dots, \mathcal{A}_n \subseteq \mathbb{R}^d$ be sets such that $\langle \theta^*, a - b \rangle \le 1$ and
$\lVert a \rVert_2 \le L$ for all $a, b \in \mathcal{A}_t$ and $t \le n$. Let $1 \le \beta_1 \le \beta_2 \le \dots \le \beta_n$.
Let actions $a_1, \dots, a_n \in \mathbb{R}^d$ and rewards $x_1, \dots, x_n \in \mathbb{R}$ [follow LinUCB](linucb.md), with
the regularization $\lambda$, the numbers $\beta_t$, the action sets $\mathcal{A}_t$ and confidence sets $C_1, \dots, C_n$,
and suppose that $\theta^* \in C_t$ for every $t \le n$. Then, with $V_t = \lambda I + \sum_{s \le t} a_s a_s^{\mathsf T}$
the [Gram matrix](elliptical-gram.md) of the actions,

$$
\sum_{t=1}^n \Big(\sup_{a \in \mathcal{A}_t} \langle \theta^*, a \rangle - \langle \theta^*, a_t \rangle\Big)
\le \sqrt{8 n \beta_n \log \frac{\det V_n}{\det V_0}}
\le \sqrt{8 d n \beta_n \log \frac{d \lambda + n L^2}{d \lambda}},
$$

where $\log$ is the
[real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
and $\sqrt{\cdot}$ the
[real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md).

## Remarks

- *Theorem 19.2.* The source's Assumption 19.1 (p. 243) collects four conditions: (a) $1 \le \beta_1 \le \beta_2 \le
  \dots \le \beta_n$; (b) $\max_{t \in [n]} \sup_{a, b \in \mathcal{A}_t} \langle \theta^*, a - b \rangle \le 1$; (c)
  $\lVert a \rVert_2 \le L$ for every $a \in \bigcup_{t=1}^n \mathcal{A}_t$; (d) for some $\delta \in (0, 1)$, with
  probability $1 - \delta$ the parameter $\theta^*$ lies in $C_t$ for every $t \in [n]$, each $C_t$ satisfying Eq.
  (19.7). Under these conditions its Theorem 19.2 (same page) bounds the regret of LinUCB, with probability $1 - \delta$,
  by $\hat R_n \le \sqrt{8 n \beta_n \log \frac{\det V_n}{\det V_0}} \le \sqrt{8 d n \beta_n \log \frac{d\lambda +
  nL^2}{d\lambda}}$. Here $\hat R_n$ is the random (pseudo-)regret $\hat R_n = \sum_{t=1}^n \max_{a \in \mathcal{A}_t}
  \langle \theta^*, a - A_t \rangle$ of Section 19.2 (p. 240), and Eq. (19.7) takes the confidence set $C_t$ to be
  closed (p. 242). The proof of Theorem 19.2 (p. 244) first uses part (d) to restrict attention to the event that
  $\theta^* \in C_t$ in every round $t \in [n]$, and names $A^*_t = \operatorname{argmax}_{a \in \mathcal{A}_t} \langle
  \theta^*, a \rangle$ an optimal action of round $t$.
- *How the page extends it.* The page extends Theorem 19.2 of the source, which also takes the confidence sets closed and
  built from the earlier actions and rewards (Eq. (19.7)) and the maximum of $\langle \theta^*, \cdot \rangle$ on each
  $\mathcal{A}_t$ attained, at the optimal actions $A_t^*$ of its proof: here neither is needed, as the proof below uses
  suprema, and the sum uses the supremum over $\mathcal{A}_t$, which is the source's maximum when it is attained.
- *Choices of the radii.* The source (p. 243) announces that Theorem 20.5 of its next chapter allows the choice
  $\sqrt{\beta_n} = \sqrt{\lambda}\, m_2 + \sqrt{2 \log(1/\delta) + d \log((d\lambda + n L^2)/(d\lambda))}$ (19.8), with
  $m_2$ any upper bound on $\lVert \theta^* \rVert_2$. Note 3 of Section 19.4 (p. 246) adds that the radii of Eq. (19.8)
  may be traded for a strictly smaller quantity computed from the data,
  $\beta_t^{1/2} = m_2 \sqrt{\lambda} + \sqrt{2 \log(1/\delta) + \log(\det(V_{t-1}) / \lambda^d)}$ (19.14). Theorem 20.5
  is the [confidence ellipsoid of regularized least squares](confidence-ellipsoid-of-regularized-least-squares.md).

## Proof

1. *Norms.* For $t \le n$, $V_{t-1} = \lambda I + \sum_{s < t} a_s a_s^{\mathsf T}$ is symmetric and positive definite,
   as $\lambda > 0$. Write $\lVert u \rVert_{V} = (u^{\mathsf T} V u)^{1/2}$. The
   [Cauchy–Schwarz inequality](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
   for the inner product $(u, v) \mapsto u^{\mathsf T} V_{t-1} v$, applied to $u$ and $V_{t-1}^{-1} b$, gives
   $\langle u, b \rangle \le \lVert u \rVert_{V_{t-1}} (b^{\mathsf T} V_{t-1}^{-1} b)^{1/2}$ for all
   $u, b \in \mathbb{R}^d$; let $q_t = a_t^{\mathsf T} V_{t-1}^{-1} a_t$. Every $\theta \in E_t$ satisfies
   $\lVert \theta - \hat\theta_{t-1} \rVert_{V_{t-1}} \le \beta_t^{1/2}$.
2. *One round.* Let $r_t = \sup_{a \in \mathcal{A}_t} \langle \theta^*, a \rangle - \langle \theta^*, a_t \rangle$. Every
   $\theta \in C_t$ lies in $E_t$, as does $\theta^*$, so step 1 and the triangle inequality for
   $\lVert \cdot \rVert_{V_{t-1}}$ give $\langle \theta, b \rangle \le \langle \theta^*, b \rangle +
   2 (\beta_t\, b^{\mathsf T} V_{t-1}^{-1} b)^{1/2}$ for every $b \in \mathbb{R}^d$. So, for every $b$, the values
   $\langle \theta, b \rangle$ with $\theta \in C_t$ are bounded above, and their supremum $\mathrm{UCB}_t(b)$ is at least
   $\langle \theta^*, b \rangle$, as $\theta^* \in C_t$; for $b = a_t$, as $C_t$ is nonempty,
   $\mathrm{UCB}_t(a_t) \le \langle \theta^*, a_t \rangle + 2 (\beta_t q_t)^{1/2}$. By the choice of $a_t$,
   $\langle \theta^*, a \rangle \le \mathrm{UCB}_t(a) \le \mathrm{UCB}_t(a_t)$ for every $a \in \mathcal{A}_t$. As
   $a_t \in \mathcal{A}_t$ and $\langle \theta^*, a - a_t \rangle \le 1$ for $a \in \mathcal{A}_t$, the supremum over
   $\mathcal{A}_t$ is a real number, and $0 \le r_t \le 1$; that supremum is at most $\mathrm{UCB}_t(a_t)$, so
   $r_t \le 2 (\beta_t q_t)^{1/2}$, as in Eq. (19.10) of the source. As $1 \le \beta_t \le \beta_n$, this gives
   $r_t \le 2 \beta_n^{1/2} \min(1, q_t^{1/2})$, so $r_t^2 \le 4 \beta_n \min(1, q_t)$.
3. *All rounds.* The Cauchy–Schwarz inequality in $\mathbb{R}^n$ gives
   $\sum_t r_t \le (n \sum_t r_t^2)^{1/2} \le (4 n \beta_n \sum_t \min(1, q_t))^{1/2}$.
4. *Conclusion.* As $V_0 = \lambda I$ is symmetric positive definite and $\lVert a_t \rVert_2 \le L$, the
   [elliptical potential lemma](elliptical-potential-lemma.md) gives
   $\sum_t \min(1, q_t) \le 2 \log(\det V_n / \det V_0) \le 2 d \log((\operatorname{trace} V_0 + n L^2) /
   (d \det(V_0)^{1/d}))$, where $\operatorname{trace} V_0 = d \lambda$ and $\det(V_0)^{1/d} = \lambda$. The square root
   is increasing, which gives both inequalities.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 19.2,
  the random pseudo-regret (p. 240); Section 19.3: Assumption 19.1, Theorem 19.2 and Eq. (19.8) (p. 243), the proof
  of Theorem 19.2 (pp. 244–245), and Note 3 of Section 19.4 with Eq. (19.14) (p. 246).
  <https://tor-lattimore.com/downloads/book/book.pdf>
