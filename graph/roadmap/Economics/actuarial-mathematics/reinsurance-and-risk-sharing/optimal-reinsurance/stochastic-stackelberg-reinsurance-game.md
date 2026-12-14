# Stochastic Stackelberg reinsurance game

Let $W$ be a one-dimensional standard Brownian motion on $[0, T]$ and $\mathbb F = (\mathcal F_t)$ its complete natural filtration. Let $a$, $\sigma$, $\theta$ and $\eta$ be positive, uniformly bounded, $\mathbb F$-adapted processes with $\eta \ge \theta$, and put $c(t) = (1 + \theta(t)) a(t)$ and $g(t) = (1 + \eta(t)) a(t)$. Let $\rho_L, \rho_F > 0$ be uniformly bounded deterministic functions. A reinsurance premium strategy $p$ and a retention strategy $q$ are $\mathbb F$-adapted processes with $p(t) \in [c(t), g(t)]$ and $q(t) \in [0, 1]$; the pair is admissible if the system

$$dX_L(t) = \bigl(\rho_L(t) X_L(t) + (1 - q(t))(p(t) - a(t))\bigr)\, dt + (1 - q(t))\, \sigma(t)\, dW(t),$$

$$dX_F(t) = \bigl(\rho_F(t) X_F(t) + \theta(t) a(t) - (1 - q(t))(p(t) - a(t))\bigr)\, dt + q(t)\, \sigma(t)\, dW(t),$$

with $X_L(0) = x_{0L} > 0$ and $X_F(0) = x_{0F} > 0$, has a unique strong solution $(X_L, X_F)$ that is continuous, adapted and satisfies $E[\sup_{t \le T} |(X_L(t), X_F(t))|^2] < \infty$. Let $\mathcal A_L$ and $\mathcal A_F$ be the sets of admissible premium and retention strategies. For continuously differentiable, strictly increasing, strictly concave $U_L, U_F : \mathbb R \to \mathbb R$ with $U'(-\infty) = +\infty$ and $U'(\infty) = 0$, the reinsurer (leader) and the insurer (follower) have payoffs

$$J_L(p, q) = E[U_L(X_L(T))], \qquad J_F(p, q) = E[U_F(X_F(T))].$$

The insurer's problem is to find a map $\alpha^*$ with $\alpha^*(\cdot, p) \in \mathcal A_F$ for every $p \in \mathcal A_L$ and

$$J_F(p, \alpha^*(\cdot, p)) = \max_{q \in \mathcal A_F} J_F(p, q), \qquad p \in \mathcal A_L;$$

the reinsurer's problem is to find $p^* \in \mathcal A_L$ with

$$J_L(p^*, \alpha^*(\cdot, p^*)) = \max_{p \in \mathcal A_L} J_L(p, \alpha^*(\cdot, p)).$$

The pair $(p^*, \alpha^*(\cdot, p^*))$ is a solution of the stochastic Stackelberg game.

## Depends on

None. The statement defines the model in full.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- L. Chen and Y. Shen, "On a new paradigm of optimal reinsurance: a stochastic Stackelberg differential game between an insurer and a reinsurer", *ASTIN Bulletin* 48(2):905–960, 2018, <https://doi.org/10.1017/asb.2018.3>, Section 2, the filtration and the space $S^2$, (2.4)–(2.10), Definition 2.1 (admissible strategies) and Definition 2.2 (the Stackelberg game).
