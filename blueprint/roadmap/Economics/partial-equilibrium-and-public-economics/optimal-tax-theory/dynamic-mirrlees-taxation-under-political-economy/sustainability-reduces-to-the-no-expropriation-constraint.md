# Sustainability and the no-expropriation constraint

Consider [sustainable mechanisms with a self-interested politician](sustainable-mechanisms-with-a-self-interested-politician.md) under
Assumptions 1–3, and write $x$ for the rents of a social plan, $K_t(h^{t-1})$ for the capital at date $t$ after the public history $h^{t-1}$, and
$L_t(h^t)$ for the aggregate labour at date $t$, where $h^t$ is the date-$t$ public history that continues $h^{t-1}$ along the
equilibrium path; the politician decides on expropriation at stage 4 of date $t$, after this labour is supplied.

1. In any sustainable mechanism, for every public history $h^{t-1}$ reached along the equilibrium path,

    $$\mathbb{E}\big[\sum_{s=0}^\infty \delta^s v(x_{t+s}(h^{t-1}))\big] \ge v\big(F(K_t(h^{t-1}), L_t(h^t))\big):$$

    the politician's continuation
   value from the plan is at least the value of expropriating all current output once.

2. The politician's sustainability constraint at date $t$ (the source's (7)) requires

    $$\mathbb{E}\big[\sum_{s=0}^\infty \delta^s v(\tilde x_{t+s})\big] \ge \max_{\tilde x'_t, \tilde K'_{t+1}, \tilde c'_t} \mathbb{E}\big[v(\tilde x'_t) + \delta\, v^c_t(\tilde K'_{t+1}, \tilde c'_t \mid \tilde M^t)\big],$$

    the maximum being over the feasible deviations of stage 4 ($\tilde x'_t \le F(K_t, L_t)$, a consumption function $\tilde c'_t \ge 0$ and

    $$\tilde K'_{t+1} = F(K_t, L_t) - \tilde x'_t - \int_I \tilde c'_t(z^{i,t})\,di \ge 0$$

    ), where $v^c_t(\tilde K'_{t+1}, \tilde c'_t \mid \tilde M^t)$ is his continuation value
    after the deviation, which may depend on the capital and consumption the deviation leaves and on the history of submechanisms
    $\tilde M^t$. When the citizens replace the politician after any departure from the plan, so that $v^c_t = 0$ for every deviation, this
    constraint is equivalent to the inequality in item 1.

Proof idea: deviating with $\xi_t = 1$, $\tilde x'_t = F(K_t, L_t)$ and $\tilde c'_t = 0$ is worth $v(F(K_t, L_t)) + \delta v^c_t$, and $v^c_t \ge 0$ because $v \ge 0$ on
$\mathbb{R}_+$; so if the inequality fails at some history reached along the path, this deviation beats the plan and the mechanism is not
sustainable. A replaced politician has no capital-market access and receives no rents, so after replacement $v^c_t = 0$ whatever the deviation, and since $v$ is
increasing the maximum in item 2 is then $v(F(K_t, L_t))$, attained at $\tilde x'_t = F(K_t, L_t)$ and $\tilde c'_t = 0$, which gives item 2.

## Depends on

- [Sustainable mechanisms with a self-interested politician](sustainable-mechanisms-with-a-self-interested-politician.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md): applied to $v$ on intervals $[a, b] \subset \mathbb{R}_+$, it turns $v' > 0$ from
  Assumption 3 into $v$ being increasing.

Otherwise the proof idea above uses only the model listed under Depends on: the politician can always deviate by expropriating all
current output; since $v(0) = 0$ and $v$ is increasing, $v \ge 0$ on $\mathbb{R}_+$, so $v^c \ge 0$, and a replaced politician, who
receives no further rents, has continuation value $0$; and since $v$ is increasing, the best deviation is worth
$v(F(K_t, L_t)) + \delta v^c$.

## Sources

- Daron Acemoglu, Mikhail Golosov and Aleh Tsyvinski, "Dynamic Mirrlees Taxation under Political Economy Constraints", *The Review of Economic Studies* 77(3) (volume dated 2010; first published online December 2009), 841–881, <https://doi.org/10.1111/j.1467-937X.2009.00587.x>, Section 3.1, Lemma 1 (inequality (8)) and its proof, with the program (4)–(7). The source's Lemma 1 also states that the best
  sustainable mechanism never replaces the initial politician along the equilibrium path. That clause is not stated here.
