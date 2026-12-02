# Sunspot cycles of the debt limit

In the [credit economy with limited commitment](credit-economy-with-limited-commitment.md), let a sunspot $s_t \in \{1, 2\}$ follow a
Markov chain with $\Pr(s_{t+1} = 1 \mid s_t = 1) = \xi_1$ and $\Pr(s_{t+1} = 2 \mid s_t = 2) = \xi_2$, and let debt limits $\phi_{s,t}$ and
contracts depend on the state. A *sunspot equilibrium* is a pair of nonnegative bounded sequences $(\phi_{1,t}, \phi_{2,t})_{t\ge1}$, with the
model's contract rule applied to $\phi_{s,t}$ in each state, solving

$$\phi_{1,t-1} = \xi_1f(\phi_{1,t}) + (1 - \xi_1)f(\phi_{2,t}),\qquad \phi_{2,t-1} = \xi_2f(\phi_{2,t}) + (1 - \xi_2)f(\phi_{1,t});$$

it is *proper* if $\phi_{1,t} \ne \phi_{2,t}$ for some $t$.

Suppose there is a unique positive steady state $\phi_s$ and $f$ is differentiable at $\phi_s$ with $f'(\phi_s) < -1$. Then there is $\eta > 0$
such that for every $h \in (0, \eta]$ the constant debt limits $\phi_1 = \phi_s - h$ and $\phi_2 = \phi_s + h$ form a proper sunspot
equilibrium for some $\xi_1, \xi_2 \in (0, 1)$ with $\xi_1 + \xi_2 < 1$.

*Proof.* Let $d = -f'(\phi_s) > 1$. By differentiability there is $\eta \in (0, \phi_s)$ with
$|f(\phi_s + u) - \phi_s + du| < \tfrac12(d - 1)|u|$ for $0 < |u| \le \eta$. For $h \in (0, \eta]$ this gives
$f(\phi_1) > \phi_s + \tfrac12(d + 1)h > \phi_2$ and $f(\phi_2) < \phi_s - \tfrac12(d + 1)h < \phi_1$, so $f(\phi_2) < \phi_1 < \phi_2 < f(\phi_1)$. Put

$$\xi_1 = \frac{\phi_1 - f(\phi_2)}{f(\phi_1) - f(\phi_2)},\qquad \xi_2 = \frac{f(\phi_1) - \phi_2}{f(\phi_1) - f(\phi_2)} ;$$

both lie in $(0, 1)$, and they make the two recursions hold with $\phi_{s,t} = \phi_s - h, \phi_s + h$ constant. The constant sequences are
nonnegative, bounded and distinct, so they form a proper sunspot equilibrium, and
$\xi_1 + \xi_2 = 1 + (\phi_1 - \phi_2)/(f(\phi_1) - f(\phi_2)) < 1$. $\square$

## Depends on

- [Credit economy with limited commitment](credit-economy-with-limited-commitment.md)

## Proof depends on

None.

## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>:
    - Section III: the sunspot construction, equation (20), Definition 2 and Proposition 5;
    - Appendix A: proof of Proposition 5.
