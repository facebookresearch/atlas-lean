# Regret of LinUCB when the confidence sets contain the parameter

Let $d \ge 1$ and $n \ge 1$ be integers, let $\lambda > 0$, $L \ge 0$ and $\theta^* \in \mathbb{R}^d$, and let
$\mathcal{A}_1, \dots, \mathcal{A}_n \subseteq \mathbb{R}^d$ be sets such that
$\langle \theta^*, a - b \rangle \le 1$ and $\lVert a \rVert_2 \le L$ for all $a, b \in \mathcal{A}_t$ and $t \le n$,
and such that, for every $t \le n$, the function $a \mapsto \langle \theta^*, a \rangle$ attains its maximum on
$\mathcal{A}_t$, at an optimal action $A_t^* \in \mathcal{A}_t$. Let $1 \le \beta_1 \le \beta_2 \le \dots \le \beta_n$.
Let actions $a_1, \dots, a_n \in \mathbb{R}^d$ and rewards $x_1, \dots, x_n \in \mathbb{R}$ [follow LinUCB](linucb.md),
with the regularization $\lambda$, the numbers $\beta_t$, the action sets $\mathcal{A}_t$ and closed confidence sets
$C_1, \dots, C_n$, and suppose that $\theta^* \in C_t(a_1, x_1, \dots, a_{t-1}, x_{t-1})$ for every $t \le n$. Then,
with $V_t = \lambda I + \sum_{s \le t} a_s a_s^{\mathsf T}$ the [Gram matrix](elliptical-gram.md) of the actions,

$$\sum_{t=1}^n \Big(\max_{a \in \mathcal{A}_t} \langle \theta^*, a \rangle - \langle \theta^*, a_t \rangle\Big)
\le \sqrt{8 n \beta_n \log \frac{\det V_n}{\det V_0}}
\le \sqrt{8 d n \beta_n \log \frac{d \lambda + n L^2}{d \lambda}},$$

where $\log$ is the
[real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
and $\sqrt{\cdot}$ the
[real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md).

## Remarks

- *Theorem 19.2.* The left side is the random pseudo-regret $\hat R_n$ of the source (Section 19.2, p. 240), for the
  actions $a_1, \dots, a_n$. The hypotheses are parts (a)–(c) of Assumption 19.1 (p. 243), the confidence sets of
  Eq. (19.7), and the optimal actions $A_t^*$ of the proof of Theorem 19.2 (p. 244). The source states the bound "with
  probability $1 - \delta$" under part (d) of Assumption 19.1, that "with probability $1 - \delta$, for all
  $t \in [n]$, $\theta^* \in C_t$" (p. 243); its proof begins "By part (d) of Assumption 19.1, it suffices to prove the
  bound on the event that $\theta^* \in C_t$ for all rounds $t \in [n]$" (p. 244).
- *Choices of the radii.* "Theorem 20.5 in the next chapter shows that $\beta_n$ may be chosen to be
  $\sqrt{\beta_n} = \sqrt{\lambda}\, m_2 + \sqrt{2 \log(1/\delta) + d \log((d\lambda + n L^2)/(d\lambda))}$, (19.8)
  where $m_2$ is an upper bound on $\lVert \theta^* \rVert_2$" (p. 243), and "$(\beta_t)_{t=1}^n$ as defined in
  Eq. (19.8) can be replaced with a data-dependent quantity that is strictly smaller:
  $\beta_t^{1/2} = m_2 \sqrt{\lambda} + \sqrt{2 \log(1/\delta) + \log(\det(V_{t-1}) / \lambda^d)}$. (19.14)" (Note 3 of
  Section 19.4, p. 246). Theorem 20.5 is the
  [confidence ellipsoid of regularized least squares](confidence-ellipsoid-of-regularized-least-squares.md).

## Proof

1. *Norms.* For $t \le n$, $V_{t-1}$ is symmetric and [positive definite](../../../../../Analysis/control-theory/recursive-least-squares/pos-def-rls-information.md). Write
   $\lVert u \rVert_{V} = (u^{\mathsf T} V u)^{1/2}$, and let $q_t = a_t^{\mathsf T} V_{t-1}^{-1} a_t$. The
   [Cauchy–Schwarz inequality](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
   for the inner product $(u, v) \mapsto u^{\mathsf T} V_{t-1} v$, applied to $u$ and $V_{t-1}^{-1} a_t$, gives
   $\langle u, a_t \rangle \le \lVert u \rVert_{V_{t-1}} q_t^{1/2}$ for every $u \in \mathbb{R}^d$. Every
   $\theta \in E_t$ satisfies $\lVert \theta - \hat\theta_{t-1} \rVert_{V_{t-1}} \le \beta_t^{1/2}$.
2. *One round.* Write $C_t$ for $C_t(a_1, x_1, \dots, a_{t-1}, x_{t-1})$, and let
   $r_t = \langle \theta^*, A_t^* - a_t \rangle$. Let $\tilde\theta_t \in C_t$ attain
   $\mathrm{UCB}_t(a_t) = \langle \tilde\theta_t, a_t \rangle$. As $\theta^* \in C_t$ and by the choice of $a_t$,
   $\langle \theta^*, A_t^* \rangle \le \mathrm{UCB}_t(A_t^*) \le \mathrm{UCB}_t(a_t) = \langle \tilde\theta_t, a_t \rangle$,
   so $r_t \le \langle \tilde\theta_t - \theta^*, a_t \rangle$. Both $\tilde\theta_t$ and $\theta^*$ lie in $E_t$, so
   step 1 and the triangle inequality for $\lVert \cdot \rVert_{V_{t-1}}$ give $r_t \le 2 (\beta_t q_t)^{1/2}$ (Eq.
   (19.10)). Also $0 \le r_t \le 1$, as $a_t \in \mathcal{A}_t$ and $\langle \theta^*, a - a_t \rangle \le 1$ for
   $a \in \mathcal{A}_t$. As $1 \le \beta_t \le \beta_n$, this gives
   $r_t \le 2 \beta_n^{1/2} \min(1, q_t^{1/2})$, so $r_t^2 \le 4 \beta_n \min(1, q_t)$.
3. *All rounds.* The Cauchy–Schwarz inequality in $\mathbb{R}^n$ gives
   $\sum_t r_t \le (n \sum_t r_t^2)^{1/2} \le (4 n \beta_n \sum_t \min(1, q_t))^{1/2}$.
4. *Conclusion.* As $V_0 = \lambda I$ is symmetric positive definite and $\lVert a_t \rVert_2 \le L$, the
   [elliptical potential lemma](elliptical-potential-lemma.md) gives
   $\sum_t \min(1, q_t) \le 2 \log(\det V_n / \det V_0) \le 2 d \log((\operatorname{trace} V_0 + n L^2) /
   (d \det(V_0)^{1/d}))$, where $\operatorname{trace} V_0 = d \lambda$ and $\det(V_0)^{1/d} = \lambda$. The square root
   is increasing, which gives both inequalities.

## Depends on

- [The LinUCB policy](linucb.md)
- [Gram matrix of the actions](elliptical-gram.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Elliptical potential lemma](elliptical-potential-lemma.md)
- [The information matrix is positive definite](../../../../../Analysis/control-theory/recursive-least-squares/pos-def-rls-information.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 19.2,
  the random pseudo-regret (p. 240); Section 19.3: Assumption 19.1, Theorem 19.2 and Eq. (19.8) (p. 243), the proof
  of Theorem 19.2 (pp. 244–245), and Note 3 of Section 19.4 with Eq. (19.14) (p. 246).
  <https://tor-lattimore.com/downloads/book/book.pdf>
