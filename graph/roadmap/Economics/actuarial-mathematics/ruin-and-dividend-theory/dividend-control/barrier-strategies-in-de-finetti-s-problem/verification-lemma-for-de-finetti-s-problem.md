# Verification lemma for de Finetti's dividend problem

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) for a spectrally negative Lévy process $X$ with discount rate $q > 0$ and [generator](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/generator-of-a-spectrally-negative-levy-process.md) $\Gamma$, suppose $X$ has paths of unbounded variation or a finite Lévy measure. Let $\pi$ be an admissible strategy whose value $v_\pi$ is [sufficiently smooth](sufficiently-smooth-functions.md), is right-continuous at $0$, and satisfies, for all $x > 0$, the Hamilton–Jacobi–Bellman inequality

$$\max\{(\Gamma - q)v_\pi(x),\ 1 - v_\pi'(x)\} \le 0.$$

If $X$ has paths of bounded variation, suppose moreover that $v_\pi'(x)$ has a finite limit as $x \downarrow 0$. Then $v_\pi(x) = v^*(x)$ for all $x \in \mathbb R$. The page assumes that $X$ has paths of unbounded variation or a finite Lévy measure, and that $v_\pi'(0+)$ is finite under bounded variation.

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): admissible strategies, $v_\pi$ and $v^*$.
- [Generator of a spectrally negative Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/generator-of-a-spectrally-negative-levy-process.md): $\Gamma$.
- [Sufficiently smooth functions for a spectrally negative Lévy process](sufficiently-smooth-functions.md): the smoothness hypothesis.

## Proof depends on

- [Lévy–Itô decomposition](../../../../../Probability/infinite-divisibility-regular-variation/levy-ito-decomposition.md), [uniqueness of the Lévy–Khintchin triple](../../../../../Probability/infinite-divisibility-regular-variation/uniqueness-of-the-levy-khintchin-triple.md) and [semimartingale](../../../../../Probability/stochastic-calculus/it-s-formula/semimartingales-with-jumps/semimartingale.md): as for the generator equation, $X$ is a semimartingale whose jumps form a Poisson point process of intensity $\nu$, with the triple that defines $\Gamma$.
- [Change-of-variables formula for semimartingales with jumps](../../../../../Probability/stochastic-calculus/it-s-formula/change-of-variables-formula-for-semimartingales-with-jumps.md) (unbounded variation) and [change of variables for functions of finite variation](../../../../../Probability/stochastic-calculus/it-s-formula/semimartingales-with-jumps/change-of-variables-for-finite-variation-functions.md) (bounded variation): applied to the controlled surplus as below.
- [Compensated integrals against a Poisson point process](../../../../../Probability/infinite-divisibility-regular-variation/compensated-integrals-against-a-poisson-point-process.md): the compensated jump sums are martingales after localization.
- [Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/levy-process.md): the strong Markov property at a stopping time.
- [Regularity of the negative half-line](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/regularity-of-the-negative-half-line.md): under unbounded variation, $X$ started at $0$ enters $(-\infty, 0)$ immediately.
- [Bounded variation and the drift decomposition](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/bounded-variation-and-the-drift-decomposition.md): under bounded variation $\sigma = 0$ and $X_t = x + \delta t - S_t$; with $\nu$ finite, $\Gamma f(x) = \delta f'(x) + \int (f(x + y) - f(x))\, \nu(dy)$ for $f$ of class $C^1$ near $x$.

Let $w = v_\pi$, so $(\Gamma - q)w \le 0$ and $w' \ge 1$ on $(0, \infty)$; as $w$ is continuous on $[0, \infty)$, $w(b) - w(a) \ge b - a$ for $0 \le a \le b$. Let $\pi'$ be admissible with dividend process $L$ and ruin time $\sigma'$, started at $x > 0$. With $L_+$ the right-continuous version of $L$, $U = X - L_+$ is a semimartingale that differs from the controlled surplus only at the countably many jump times of $L$, and admissibility keeps $U \ge 0$ before $\sigma'$. Let $R_n$ be the first time $U > n$.

*Unbounded variation.* For $\varepsilon > 0$ let $T_\varepsilon$ be the first time $U < \varepsilon$, let $F_\varepsilon \in C^2(\mathbb R)$ equal $w$ on $[\varepsilon, \infty)$, and put $T = T_\varepsilon \wedge R_n$. Apply the formula to $F_\varepsilon(U)$ up to $t \wedge T$, integrate $e^{-qs}$ by parts, replace $F_\varepsilon$ by $w$ in the final jump and compensate the jumps of $X$ as for the generator equation. The jumps of $L_+$ contribute $w(U_s) - w(U_s + \Delta L_s) \le -\Delta L_s$, its continuous part contributes $-\int w'(U_{s-})\, dL^c_s \le -\int dL^c_s$, and the drift, diffusion and compensator terms give $\int e^{-qs}(\Gamma - q)w(U_{s-})\, ds \le 0$. Hence

$$e^{-q(t \wedge T)}w(U_{t \wedge T}) + L_{0+} + \int_{(0, t \wedge T)} e^{-qs}\, dL_s \le w(x) + M_{t \wedge T}$$

with $M$ a local martingale, $M_0 = 0$. When $t \wedge T = 0$ the display is $w(x - L_{0+}) + L_{0+} \le w(x)$, the increment bound above, as $0 \le L_{0+} \le x$ by the definition of admissibility. Localizing $M$, taking expectations, and letting $t, n \to \infty$ with $w \ge 0$ and monotone convergence gives $E_x\bigl[L_{0+} + \int_{(0, T_\varepsilon)} e^{-qs}\, dL_s\bigr] \le w(x)$. As $\varepsilon \downarrow 0$, $T_\varepsilon$ increases to a time $T_0$ at which $U$ jumps below $0$ or equals $0$. In the second case, by the strong Markov property at $T_0$ and the regularity of $(-\infty, 0)$, $X - X_{T_0}$ takes negative values immediately after $T_0$, and so does $U \le X - X_{T_0}$. So $T_0 = \sigma'$ and $v_{\pi'}(x) \le w(x)$.

*Bounded variation.* Then $\nu$ is finite. Let $F$ equal $w$ on $[0, \infty)$ and $w(0) + w'(0+)\, x$ on $(-\infty, 0)$, a function of class $C^1$ on $\mathbb R$. Apply the finite-variation formula to $F(U)$ pathwise up to $t \wedge \sigma' \wedge R_n$, replace $F$ by $w$ at the final jump, and compensate the jumps of $X$ by $\int\!\int (w(U_{s-} + y) - w(U_{s-}))\, \nu(dy)\, ds$. On $\{s : U_{s-} > 0\}$ the terms are bounded as before. On $\{s : U_{s-} = 0\}$, where $U$ stays at $0$ between jumps, $dL^c_s = \delta\, ds$ for almost every such $s$, and the drift, dividend and compensator terms combine to $e^{-qs}\bigl(\delta - (q + \nu(\mathbb R))\, w(0)\bigr)\, ds$. This is $\le 0$: letting $x \downarrow 0$ in $(\Gamma - q)w(x) \le 0$, by dominated convergence with $\nu$ finite, gives $\delta\, w'(0+) \le (q + \nu(\mathbb R))\, w(0)$, and $w'(0+) \ge 1$. The conclusion follows as before, without $\varepsilon$.

As $\pi'$ is arbitrary, $w = v_\pi \ge v^* \ge v_\pi$.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 5, Lemma 4, with its proof referred to the second source.
- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, Section 5.4, Proposition 4(i) with its proof (printed pp. 172–174).
