# Higher-order belief weights in a forward-looking beauty contest

Let $\alpha, \gamma > 0$, put $\delta = \gamma + \alpha$ and $p = \alpha/\delta \in (0, 1)$, and fix a horizon $T \ge 1$. Let $V$ be a real vector space, $\Theta \in V$, and $\bar E : V \to V$ a linear map (the average expectation
operator, the same at all dates $t \le T - 1$). Define $a_T = \Theta$ and, for $t = T-1, \dots, 0$, the source's (16):

$$a_t = \gamma^{T-t}\,\bar E\,\Theta + \alpha\sum_{k=1}^{T-t}\gamma^{k-1}\,\bar E\,a_{t+k} .$$

1. *Belief representation* (Lemma 2). $a_0 = \sum_{h=1}^T\chi_{h,T}\,\bar E^h\Theta$ for weights $\chi_{h,T} > 0$.
2. *Complete information* (Lemma 1). If $\bar E^h\Theta = \bar E\Theta$ for all $h \ge 1$, then $a_0 = \delta^T\bar E\Theta$.
3. *Horizon shifts weight to higher orders* (Theorem 2). For $1 \le h \le T$, the share $s_{h,T}/s_{T,T}$ with $s_{h,T} = \sum_{r=1}^h\chi_{r,T}$ is strictly decreasing in $T \ge h$
    and tends to $0$ as $T \to \infty$.

4. *Attenuation and the horizon effect* (Theorem 1(ii)–(iii), conditional). Suppose now that $V$ is a space of square-integrable random variables with $\operatorname{var}(\bar E\Theta) > 0$, and let

    $$\beta_h = \frac{\operatorname{cov}(\bar E^h\Theta, \bar E\Theta)}{\operatorname{var}(\bar E\Theta)},\qquad \phi_T = \frac{\operatorname{cov}(a_0, \bar E\Theta)}{\operatorname{var}(\bar E\Theta)} .$$

    Then

    $$\frac{\phi_T}{\delta^T} = \sum_{h=1}^T\frac{\chi_{h,T}}{\delta^T}\beta_h .$$

    If, as the source's Proposition 3 asserts for incomplete information, $\beta_1 = 1$ and $(\beta_h)_{h\ge1}$ is strictly decreasing with values in $(0, 1]$, then $\phi_T/\delta^T < 1$ for every $T \ge 2$ (and $= 1$ for
    $T = 1$), and $\phi_T/\delta^T$ is strictly decreasing in $T$.

*Proof.*

*Part 1.* We show that the weights are $\chi_{h,T} = \delta\binom{T-1}{h-1}\gamma^{T-h}\alpha^{h-1}$, so that $\chi_{h,T}/\delta^T = P(B_{T-1} = h - 1)$ for $B_{T-1} \sim \mathrm{Bin}(T-1, p)$; they are positive and sum to $\delta^T$.

- *Polynomial form.* For $n = T - t$, write $a_t = P_n(\bar E)\Theta$, with $P_0 = 1$. The recursion says

    $$P_n(x) = x\bigl[\gamma^n + \alpha\sum_{k=1}^n\gamma^{k-1}P_{n-k}(x)\bigr]$$

    for $n \ge 1$.

- *Closed form.* We show $P_n(x) = \delta x(\gamma + \alpha x)^{n-1}$ for $n \ge 1$ by strong induction. It holds for $n = 1$. For $n \ge 2$, with $u = \gamma + \alpha x$,

    $$\alpha\sum_{k=1}^{n-1}\gamma^{k-1}P_{n-k}(x) = \delta\,(u - \gamma)\sum_{k=1}^{n-1}\gamma^{k-1}u^{n-k-1} = \delta\,(u^{n-1} - \gamma^{n-1}),$$

    using $\alpha x = u - \gamma$ and the telescoping identity

    $$(u - \gamma)\sum_{k=1}^{n-1}\gamma^{k-1}u^{n-k-1} = u^{n-1} - \gamma^{n-1}$$

    of polynomials. Adding the $k = n$ term $\alpha\gamma^{n-1}P_0 = \alpha\gamma^{n-1}$,

    $$\gamma^n + \alpha\sum_{k=1}^n\gamma^{k-1}P_{n-k}(x) = \gamma^n + \delta u^{n-1} - \delta\gamma^{n-1} + \alpha\gamma^{n-1} = \delta u^{n-1},$$

    because $\delta - \alpha = \gamma$. Hence $P_n(x) = \delta xu^{n-1}$.

- *Coefficients.* Expanding $(\gamma + \alpha x)^{T-1}$ by the binomial theorem gives $\chi_{h,T}$. Since $\delta^{T-1} = (\gamma + \alpha)^{T-1}$, $\chi_{h,T}/\delta^T = \binom{T-1}{h-1}(1-p)^{T-h}p^{h-1}$.

*Part 2.* By part 1, $a_0 = \sum_h\chi_{h,T}\,\bar E\Theta = \delta^T\bar E\Theta$.

*Part 3.*

- *Share as a binomial probability.* By the proof of part 1, $s_{h,T}/s_{T,T} = P(B_{T-1} \le h-1)$.
- *Monotonicity.* Write $B_T = B_{T-1} + \xi$ with $\xi \sim \mathrm{Bernoulli}(p)$ independent. Then $P(B_T \le m) = P(B_{T-1} \le m) - p\,P(B_{T-1} = m)$, and $P(B_{T-1} = m) > 0$ for $0 \le m \le T - 1$.
- *Limit.* By Chebyshev's inequality, $P(B_{T-1} \le h - 1) \to 0$, since $\mathbb E B_{T-1} = (T-1)p \to \infty$ while the standard deviation is $O(\sqrt T)$.

*Part 4.*

- *Formula.* The formula follows from part 1 by bilinearity of the covariance, and by the proof of part 1 it equals $\mathbb E\,\beta_{1 + B_{T-1}}$.
- *Bound.* $\mathbb E\,\beta_{1+B_{T-1}} < 1$ when $T \ge 2$, because $P(B_{T-1} \ge 1) > 0$ and $\beta_h < 1$ for $h \ge 2$. For $T = 1$, $B_0 = 0$.
- *Monotonicity.* For a strictly decreasing $f$ on $\{1, \dots, T+1\}$, Abel summation gives

    $$\mathbb E f(1 + B) = f(T+1) + \sum_{m=0}^{T-1}P(B \le m)\bigl(f(m+1) - f(m+2)\bigr)$$

    for $B \in \{B_{T-1}, B_T\}$. Every difference $f(m+1) - f(m+2)$ is positive, and $P(B_T \le m) < P(B_{T-1} \le m)$ for $0 \le m \le T-1$ by part 3. So $\mathbb E\beta_{1+B_T} < \mathbb E\beta_{1+B_{T-1}}$. $\square$

In the source, $a_t$ is the aggregate action (for instance aggregate spending), $\Theta$ the fundamental in period $T$ (for instance the real interest rate the central bank announces), and $\bar E$ the cross-sectional
average of individual expectations, which under its Assumption 1 (no learning before $T$) is the same at all $t \le T-1$. The coefficients $\gamma$ and $\alpha$ are its partial- and general-equilibrium effects, and $\delta^T$ is
the complete-information response $\phi^*_T$. The source states Lemma 2 with positive weights $\chi_{h,T}$. The proofs above are this page's own.
Proposition 3 (that $\beta_h$ is in $(0, 1)$ and strictly decreasing for $h \ge 2$ under incomplete information) is taken as a hypothesis in part 4; the source's Proposition 4 (the limit) is stated on [consensus and the long-horizon limit](consensus-and-the-long-horizon-limit.md). Its
application to the New Keynesian model (Sections III and V) and its relaxation of Assumption 1 are not stated here.

## Depends on

None.

## Proof depends on

- [Chebyshev's inequality](../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Sources

- G.-M. Angeletos and C. Lian, "Forward guidance without common knowledge", *American Economic Review* 108(9):2477–2512, 2018, <https://doi.org/10.1257/aer.20161996>, Section IV.B–C, equations (14)–(21), Lemmas 1–2, Theorems 1–2 and Proposition 3 (pp.2492–2497).
