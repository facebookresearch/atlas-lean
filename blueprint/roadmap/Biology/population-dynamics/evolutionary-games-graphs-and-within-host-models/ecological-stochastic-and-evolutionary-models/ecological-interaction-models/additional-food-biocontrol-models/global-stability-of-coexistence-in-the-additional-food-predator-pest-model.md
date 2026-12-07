# Global stability of coexistence in the additional-food predator–pest model

**Model.** A predator $y(t)$ with a Holling type II response hunts a pest $x(t)$ and is also supplied with additional food (AF) of quantity $\xi \ge 0$ and quality $1/\alpha > 0$:

$$\frac{dx}{dt} = x\left(1 - \frac{x}{\gamma}\right) - \frac{xy}{1 + \alpha\xi + x}, \qquad \frac{dy}{dt} = \frac{\beta (x + \xi)\, y}{1 + \alpha\xi + x} - \delta y,$$

with pest carrying capacity $\gamma > 0$, conversion rate $\beta > 0$ and predator death rate $\delta > 0$. Set

$$\hat\delta = \delta - \frac{\beta\xi}{1 + \alpha\xi},$$

the predator's effective death rate once the AF is accounted for at zero pest density.

**Theorem.** Suppose $\hat\delta > 0$ and a positive coexistence equilibrium exists. If

$$\gamma < \frac{(1 + \alpha\xi)(\beta + \hat\delta)}{\beta - \hat\delta},$$

then the coexistence equilibrium is globally asymptotically stable for positive initial data.

## Remarks

The source's version, its Corollary 1: "Consider the classical AF model in [23]. Then, under the parametric restrictions $\gamma < \frac{(1+\alpha\xi)(\beta+\hat\delta)}{\beta-\hat\delta}$, where, $\hat\delta = \delta - \frac{\beta\xi}{1+\alpha\xi}$, we have the solution $(x, y)$ to the classical AF model, which is globally asymptotically stable." It states no condition on $\hat\delta$ or on the equilibrium, but it presupposes both: it concerns the classical model's coexistence equilibrium, its proof treats $\hat\delta$ as the death rate of a comparison system (its $\tilde\delta$ at $q_1 = q_2 = 0$), and its Remark 9 takes $\hat\delta > 0$ to follow from a positive interior equilibrium.

The source compares the condition with the earlier one: "In [23], it is stated that the coexistence equilibrium of the classical AF model is globally stable if $\gamma < 1+\alpha\xi$. The condition $\gamma < 1+\alpha\xi$ is highly restrictive and limits pest carrying capacity to essentially the amount of AF available" (Remark 8), and "All in all, the derived condition is a clear improvement over the condition derived in [23], as long as $\beta > \hat\delta$, because $\left(\frac{\beta+\hat\delta}{\beta-\hat\delta}\right) > 1$, this follows geometrically as long as there exists a positive interior equilibrium, then $\hat\delta > 0$" (Remark 9). Its last clause, that a positive interior equilibrium gives $\hat\delta > 0$, fails, see the Expansion.

The source proves Corollary 1 as "a direct application of Lemmas 10, 12 and Theorem 3, applied to the special case when $q_1 = q_2 = 0$", the drift-free case of its two-patch model. Its Lemma 10 shows the global stability of a comparison system, with the AF term $\beta\xi/(1+\alpha\xi+x)$ replaced by its maximum $\beta\xi/(1+\alpha\xi)$, through a Lyapunov function whose derivative it argues is nonpositive, and its proof of Theorem 3 bounds the predator density between those of two comparison systems and passes to the limit along parameters $\xi_n \to 0$, $\alpha_n\xi_n \to \alpha\xi$, "via standard $C^1$ theory of dynamical systems, with respect to parameters". This does not give the claim, see the Expansion.

## Expansion

Derived here, not stated in the source: the claim follows from a change of parameters and a theorem of Hsu, Hubbell and Waltman. Write $D = 1+\alpha\xi$, and suppose $\hat\delta > 0$ and a positive equilibrium $(x^*, y^*)$. Its predator equation gives $(\beta-\delta)x^* = D\hat\delta$, so $\beta > \delta$, and $x^* = D\hat\delta/(\beta-\delta)$, with $x^* < \gamma$ as $y^* = (1 - x^*/\gamma)(D + x^*) > 0$. As $D\hat\delta = \delta D - \beta\xi$, the predator's per-capita growth rate is

$$\frac{\beta(x+\xi)}{D+x} - \delta = \frac{(\beta-\delta)x - D\hat\delta}{D+x} = \frac{mx}{D+x} - \hat\delta, \qquad m = \beta - \delta + \hat\delta,$$

so at positive densities the model is the Rosenzweig–MacArthur system for a prey $S$ and a predator $P$, $S' = rS(1 - S/K) - (m/Y)PS/(a+S)$, $P' = P\big(mS/(a+S) - D_0\big)$, with $r = 1$, $K = \gamma$, $m = Y = \beta - \delta + \hat\delta$, $a = D$ and $D_0 = \hat\delta$, all positive. Its break-even density $a/(m/D_0 - 1) = D\hat\delta/(\beta-\delta)$ is $x^*$. Hsu, Hubbell and Waltman prove that for this system with $b^* = m/D_0$ and $0 < a/(b^*-1) < K \le a + 2a/(b^*-1)$ every solution from positive initial data converges to the coexistence equilibrium (their Lemma 4.5(ii)), which is asymptotically stable when $K < a + 2a/(b^*-1)$ (their Lemma 4.3(ii)); as Cheng recalls it, "If $\lambda < K \le a + 2\lambda$, then the critical point $(\lambda, x^*)$, $x^* = (\gamma y/m)(1-\lambda/K)(a+\lambda)$, of (2) is asymptotically stable and $\lim S(t) = \lambda$, $\lim x(t) = x^*$" (Section 1, pp. 541–542) (there $x$ is the predator and $x^*$ its equilibrium density), where $\lambda = a/(b-1)$, $b = m/D_0$ and their $\gamma$ is the prey's intrinsic growth rate. Here $\lambda = x^* < \gamma = K$, and as $\hat\delta \le \delta$,

$$\frac{D(\beta+\hat\delta)}{\beta-\hat\delta} = D + \frac{2D\hat\delta}{\beta-\hat\delta} \le D + \frac{2D\hat\delta}{\beta-\delta} = a + 2\lambda,$$

so the page's threshold gives $K < a + 2\lambda$, and the coexistence equilibrium is globally asymptotically stable for positive initial data, and, as Cheng's case (ii) recalls, even up to $\gamma \le 1 + \alpha\xi + 2x^*$.

Derived here, not stated in the source: $\hat\delta > 0$ and a positive equilibrium force $\beta > \delta \ge \hat\delta$, by the first step above and $\hat\delta = \delta - \beta\xi/(1+\alpha\xi)$, with $\delta > \hat\delta$ exactly when $\xi > 0$. At $\xi = 0$ the two are equal: for $\gamma = 3$, $\beta = 1$, $\delta = 1/2$, $\alpha = 1$ and $\xi = 0$, $\hat\delta = \delta = 1/2$ and $(1, 4/3)$ is a positive equilibrium.

Derived here, not stated in the source: a positive equilibrium alone does not give $\hat\delta > 0$, so the last clause of Remark 9 fails. For $\gamma = 10$, $\beta = 1/2$, $\delta = 1$, $\alpha = 1/10$ and $\xi = 10$, $\hat\delta = 1 - 5/2 = -3/2$, while $(6, 16/5)$ is a positive equilibrium: $\beta(6 + 10)/(2 + 6) = 1 = \delta$ and $(1 - 6/10)(2 + 6) = 16/5$.

Derived here, not stated in the source: the source's proof does not establish the claim. The derivative of the Lyapunov function of its Lemma 10 is $\big(p(x) - p(\tilde x^*)\big)\big(h(x) - h(\tilde x^*)\big)$, with $p$ increasing, $h(x) = (1 - x/k_p)(1 + \alpha\xi + x)$ and $\tilde x^*$ the comparison system's equilibrium, and $h(x) - h(\tilde x^*) = (x - \tilde x^*)(k_p - 1 - \alpha\xi - x - \tilde x^*)/k_p$; so it is nonpositive for all $x > 0$ only when $k_p \le 1 + \alpha\xi + \tilde x^*$, not up to the threshold $1 + \alpha\xi + 2\tilde x^*$. A bound on the predator equation alone does not order the solutions of the planar systems, and continuous dependence on parameters controls solutions on bounded time intervals only, not their limits as $t \to \infty$.

## Sources

- Urvashi Verma, Aniket Banerjee and Rana D. Parshad, "T(w)o Patch or Not T(w)o Patch: A Novel Biocontrol Model", Mathematical Methods in the Applied Sciences 49 (2026), 14697–14743, <https://doi.org/10.1002/mma.70800>; Section 2.3.1 (Lemmas 9–12, Theorem 3) and Section 2.4 (Remarks 8–9, Corollary 1); the same numbering in arXiv:2310.17003v2, Sections 2.3 and 2.4.
- S. B. Hsu, S. P. Hubbell and P. Waltman, "Competing predators", SIAM J. Appl. Math. 35 (1978), 617–625: Section 4, Lemmas 4.3–4.5, pp. 621–623.
- K.-S. Cheng, "Uniqueness of a limit cycle for a predator-prey system", SIAM J. Math. Anal. 12 (1981), 541–548: Section 1, pp. 541–542, recalling the results of Hsu, Hubbell and Waltman.
