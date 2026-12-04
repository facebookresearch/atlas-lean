# Optimal targeting rule at the zero bound

In the [log-linear economy with a zero lower bound](log-linear-economy-with-a-zero-lower-bound.md), the commitment problem is to minimize the loss over
state-contingent paths of $(\pi_t, x_t, i_t)$ subject to the aggregate-supply relation and to the IS relation with $i_t \ge 0$, which combine into

$$x_t \le \mathbb{E}_tx_{t+1} + \sigma\bigl(r^n_t + \mathbb{E}_t\pi_{t+1}\bigr),$$

with equality whenever $i_t > 0$. With multipliers $\varphi_{1t}$ for this inequality and $\varphi_{2t}$ for the aggregate-supply relation, the source
states, following Jung, Teranishi and Watanabe, that the first-order conditions for an optimal policy commitment are its equations (29)–(31):

$$\pi_t + \varphi_{2t} - \varphi_{2,t-1} - \beta^{-1}\sigma\varphi_{1,t-1} = 0,\qquad \lambda x_t + \varphi_{1t} - \beta^{-1}\varphi_{1,t-1} - \kappa\varphi_{2t} = 0,\qquad \varphi_{1t} \ge 0,\ i_t \ge 0,\ \varphi_{1t}i_t = 0 .$$

**Targeting rule** (the source's (32)–(34)). Let $\tilde p_t = p_t + \frac\lambda\kappa x_t$ be the output-gap-adjusted price level. In each period there is a
predetermined target $p^*_t$, and the central bank "chooses the interest rate $i_t$ to achieve the target relation" $\tilde p_t = p^*_t$ "if this is
possible. If it is not possible, even by lowering the nominal interest rate to zero, then $i_t = 0$". With the shortfall $\Delta_t = p^*_t - \tilde p_t$, the
target for the next period is

$$p^*_{t+1} = p^*_t + \beta^{-1}(1 + \kappa\sigma)\Delta_t - \beta^{-1}\Delta_{t-1} .$$

The rule's choice of $i_t$ is read here as $\Delta_t \ge 0$ and $\Delta_ti_t = 0$: the target is met whenever $i_t > 0$, and otherwise $i_t = 0$ with the gap-adjusted
price level below target.

**Theorem.** Let $(p_t, x_t, i_t, p^*_t)$ be given for $t \ge -1$, with $\pi_t = p_t - p_{t-1}$, $i_t \ge 0$, and $\tilde p_t$, $\Delta_t$ as above. For $t \ge 0$ put

$$\varphi_{1t} = \kappa\Delta_t,\qquad \varphi_{2t} = p^*_t - \beta^{-1}\Delta_{t-1} - p_t .$$

1. The second first-order condition holds for every $t \ge 1$.
2. For every $t \ge 1$, the first first-order condition holds at $t$ if and only if the target recursion holds from $t - 1$ to $t$.
3. For every $t \ge 0$, the conditions $\varphi_{1t} \ge 0$ and $\varphi_{1t}i_t = 0$ hold if and only if $\Delta_t \ge 0$ and $\Delta_ti_t = 0$.

So the path follows the targeting rule, in the reading above, in every period $t \ge 0$, with the target recursion for all $t \ge 0$, if and only if
these multipliers satisfy the first-order conditions in every period $t \ge 1$, and their sign and complementarity conditions in every period
$t \ge 0$.

*Proof.* Put $q_t = p^*_t - \beta^{-1}\Delta_{t-1}$ for $t \ge 0$, so that $\varphi_{2t} = q_t - p_t$.

- *Part 1.* For $t \ge 1$,

    $$\lambda x_t + \varphi_{1t} - \beta^{-1}\varphi_{1,t-1} - \kappa\varphi_{2t} = \lambda x_t + \kappa\Delta_t - \kappa p^*_t + \kappa p_t = \kappa(\tilde p_t - p^*_t) + \kappa\Delta_t = 0 .$$

- *Part 2.* For $t \ge 1$,

    $$\pi_t + \varphi_{2t} - \varphi_{2,t-1} = (p_t - p_{t-1}) + (q_t - p_t) - (q_{t-1} - p_{t-1}) = q_t - q_{t-1},$$

    so the first condition reads $q_t - q_{t-1} = \beta^{-1}\sigma\kappa\Delta_{t-1}$. Substituting $q_t$ and $q_{t-1}$, this is

    $$p^*_t = p^*_{t-1} + \beta^{-1}(1 + \kappa\sigma)\Delta_{t-1} - \beta^{-1}\Delta_{t-2},$$

    the target recursion from $t - 1$ to $t$.

- *Part 3.* Since $\kappa > 0$, $\varphi_{1t} \ge 0$ if and only if $\Delta_t \ge 0$, and $\varphi_{1t}i_t = 0$ if and only if $\Delta_ti_t = 0$. $\square$

The source states that the rule "does indeed achieve the optimal commitment solution" with the words "It can be verified"; the theorem is that
verification, a direct substitution between its displays (29)–(31) and (32)–(34). That the first-order conditions characterize the optimal
commitment is the result of Jung, Teranishi and Watanabe that the source cites, and is taken from the source as given; no further optimality
claim is made here. The source's welfare comparison of this rule with a constant target $\tilde p_t = p^*$ (a table of discounted losses) and its
Figures 3–8 are not stated here. The proof is this page's own.

## Depends on

- [Log-linear economy with a zero lower bound](log-linear-economy-with-a-zero-lower-bound.md)

## Proof depends on

None.

## Sources

- G. B. Eggertsson and M. Woodford, "The zero bound on interest rates and optimal monetary policy", *Brookings Papers on Economic Activity* 2003(1):139–233, <https://doi.org/10.1353/eca.2003.0010>, equations (28)–(35) with footnotes 40–46 (printed pp.174–186); the first-order conditions (29)–(31) on p.175 and the rule (32)–(34) with the sentence after it on p.182.
