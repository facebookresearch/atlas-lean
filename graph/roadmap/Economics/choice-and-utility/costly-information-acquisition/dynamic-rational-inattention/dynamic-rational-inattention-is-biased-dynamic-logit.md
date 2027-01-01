# Dynamic rational inattention is dynamic logit with an endogenous bias

*Setting.* In periods $t = 1, 2, \dots$ an agent chooses an action $a_t$ from a finite set $A$. A state $\theta_t$ lies in a finite set $\Theta_t$, the sequence of states is drawn from a prior $\pi$ on $\prod_t \Theta_t$, and $b^t = (b_1, \dots, b_t)$ denotes a history. After acting in period $t$ the agent observes a costless signal $y_t$ in a finite set $Y$ with given distributions $g_t(y_t \mid \theta^t, a^t, y^{t-1})$. Flow utilities $u_t(a^t, \theta^t)$ are uniformly bounded, and payoffs at $t$ are discounted by $\delta(t) = \prod_{t' \le t} \delta_{t'}$ with $\delta_{t'} \in [0, 1]$ and $\limsup_t \delta_t < 1$. Write $\omega^t = (\theta^t, a^{t-1}, y^{t-1})$ and call $z^{t-1} = (a^{t-1}, y^{t-1})$ a decision node. A *choice rule* $p$ is a system of distributions $p_t(a_t \mid \omega^t)$ on $A$. The *dynamic rational inattention problem* is

$$\max_p\ \mathbb E\Big[\sum_{t=1}^\infty \delta(t)\big(u_t(a^t, \theta^t) - I(\theta^t; a_t \mid a^{t-1}, y^{t-1})\big)\Big],$$

with $I$ the conditional mutual information and the expectation over sequences $(\theta_t, a_t, y_t)_t$ induced by $p$, $\pi$ and $g$. For payoff functions $v = (v_t(a_t, \omega^t))_t$, a choice rule $r$ is a *dynamic logit rule under $v$* if

$$r_t(a_t \mid \omega^t) = \frac{\exp \hat v_t(a_t, \omega^t)}{\sum_{a'_t} \exp \hat v_t(a'_t, \omega^t)}, \qquad \hat v_t(a_t, \omega^t) = v_t(a_t, \omega^t) + \delta_{t+1}\, \mathbb E\big[V_{t+1}(\omega^{t+1}) \mid a_t, \omega^t\big],$$

where the continuation values are bounded, uniformly in $t$ and $\omega^t$, and satisfy $V_t(\omega^t) = \log \sum_{a_t} \exp \hat v_t(a_t, \omega^t)$; and

$$\mathcal V(v) = \mathbb E_{\theta_1}[V_1(\theta_1, \emptyset, \emptyset)].$$

A *default rule* $q$ is a system of distributions $q_t(a_t \mid z^{t-1})$, and $u + \log q$ denotes the payoffs

$$v_t(a_t, \theta^t, a^{t-1}, y^{t-1}) = u_t(a^t, \theta^t) + \log q_t(a_t \mid a^{t-1}, y^{t-1})$$

(with $\log 0 = -\infty$ and $\exp(-\infty) = 0$). For a choice rule $p$,

$$p_t(a_t \mid z^{t-1}) = \mathbb E_{\theta^t}[p_t(a_t \mid \theta^t, z^{t-1}) \mid z^{t-1}].$$

**Theorem.** Let $q$ be a default rule maximizing $\mathcal V(u + \log \tilde q)$ over default rules $\tilde q$. Then the dynamic logit rule $p$ under the payoffs $u + \log q$ solves the dynamic rational inattention problem, and $q_t(a_t \mid z^{t-1}) = p_t(a_t \mid z^{t-1})$ at every decision node $z^{t-1}$ with $\delta(t) > 0$ that is reached with positive probability under $p$ and $g$.

The condition $\delta(t) > 0$ is needed. Let $\delta_1 = 1$ and $\delta_t = 0$ for $t \ge 2$, with one state, two actions and period-$2$ utilities $0$ and $1$. Then period $2$ does not enter $\mathcal V$, so the uniform $q_2$ is optimal, but $p_2$ gives the two actions probabilities in the ratio $1 : e$.

## Depends on

None beyond the definitions on this page.

## Sources

- J. Steiner, C. Stewart and F. Matějka, "Rational inattention dynamics: inertia and delay in decision-making", *Econometrica* 85(2) (2017), 521–553, <https://doi.org/10.3982/ECTA13636>, Section 2 (model, Definition 1, and Lemma 1, by which the problem in costly signals is equivalent to the problem over choice rules stated here) and Section 3.1 (Definition 2, dynamic logit; default rules; Theorem 1 with (5)). Read in the peer-reviewed accepted version deposited in the University of Edinburgh repository, which identifies itself as the peer-reviewed version of this Econometrica article. The source normalizes the information cost parameter to 1.
