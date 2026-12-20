# The policy optimisation problem in ILOVETOCONBANDITS

Fix $0<\delta<1$ and a round $t\ge1$; the algorithm uses (OP) at each epoch endpoint $t=\tau_m$, writing $\mu_m$ for the parameter $\mu$ below. For the bandit history $H_t$ with positive logged probabilities, define the inverse propensity scores and estimated policy rewards by

$$
\widehat r_i(a)=\frac{r_i(a_i)\mathbf 1\{a_i=a\}}{p_i(a_i)},\qquad
\widehat R_t(\pi)=\frac1t\sum_{i=1}^t\widehat r_i(\pi(x_i)).
$$

Choose $\pi_t$ maximizing $\widehat R_t$ over $\Pi$. Set $\widehat{\operatorname{Reg}}_t(\pi)=\widehat R_t(\pi_t)-\widehat R_t(\pi)$ and

$$
\mu=\min\left\{\frac{1}{2K},\sqrt{\frac{\ln(16t^2|\Pi|/\delta)}{Kt}}\right\},\qquad
b_\pi=\frac{\widehat{\operatorname{Reg}}_t(\pi)}{100\mu}.
$$

For nonnegative policy weights $Q$ write

$$
Q^\mu(a\mid x)=(1-K\mu)\sum_{\pi:\,\pi(x)=a}Q(\pi)+\mu.
$$

The problem **(OP)** asks for such weights with $\sum_{\pi\in\Pi}Q(\pi)\le 1$ satisfying

$$
\sum_{\pi\in\Pi}Q(\pi)b_\pi\le 2K,\qquad
\frac1t\sum_{i=1}^t\frac{1}{Q^\mu(\pi(x_i)\mid x_i)}\le 2K+b_\pi
\quad(\pi\in\Pi).
$$

The second constraint uses the weights as they stand, without assigning any missing mass to a policy. Each round contributes once, including repeated contexts.

## Depends on

- [Policy classes and the arg max oracle for i.i.d. contextual bandits](policy-class-and-arg-max-oracle.md)

## Proof depends on

None.

## Sources

- A. Agarwal, D. Hsu, S. Kale, J. Langford, L. Li and R. E. Schapire, [*Taming the Monster: A Fast and Simple Algorithm for Contextual Bandits*](https://proceedings.mlr.press/v32/agarwalb14.pdf), ICML 2014, PMLR 32(2), pp. 1638-1646, §§2.1, 2.2 (1), 2.4 and 3 (Algorithm 1 and (OP), (2)-(3)).
