# In a drift-diffusion model, accuracy moves with the boundary

*Setting.* Let $A = \{l, r\}$ and $T = [0, \infty)$. A *choice process* is a probability distribution $P$ on $A \times T$ (the chosen alternative and the decision time); assume $P$ has full support, so that conditional probabilities given stopping at $t$ are well defined. Let $p(t)$ be the probability of making the correct choice conditional on stopping at time $t$. There is *increasing* (*decreasing*, *constant*) *accuracy* if $p$ is monotone increasing (monotone decreasing, constant).

Let $Z_t = \delta t + \alpha \sqrt 2\, B_t$ with $B$ a standard Brownian motion, $\alpha > 0$, and drift $\delta \ne 0$, where $\delta > 0$ if $l$ is the correct choice and $\delta < 0$ if $r$ is. A *boundary* is a function $b : \mathbb R_+ \to \mathbb R$ for which the hitting time $\tau = \inf\{t \ge 0 : |Z_t| \ge b(t)\}$ is finite with probability one. $P(\delta, \alpha, b)$ is the choice process of $(\text{choice}, \tau)$ when $l$ is chosen if $Z_\tau = b(\tau)$ and $r$ if $Z_\tau = -b(\tau)$. $P$ has a *DDM representation* $(\delta, \alpha, b)$ if $P = P(\delta, \alpha, b)$. The page assumes that $b$ is continuous and that the two parts of the law of $\tau$, on $\{Z_\tau = b(\tau)\}$ and on $\{Z_\tau = -b(\tau)\}$, have continuous densities $g_+$ and $g_-$ on $(0, \infty)$ with $g_+ + g_- > 0$ there; then $p(t)$ is $g_+(t)/(g_+(t) + g_-(t))$ if $l$ is correct and $g_-(t)/(g_+(t) + g_-(t))$ if $r$ is, for $t > 0$.

**Theorem.** If $P$ has a DDM representation $(\delta, \alpha, b)$, then $P$ displays increasing, decreasing or constant accuracy if and only if $b$ is increasing, decreasing or constant, respectively.

The statement holds with "increasing" read weakly or strictly, applied to $p$ and $b$ alike.

## Depends on

None beyond the definitions on this page.

## Proof depends on

The source's proof (Appendix A) uses (1) that the stopping time has a density, (2) the Gaussian marginal density of Z_t, (3) reflection symmetry of paths, and (4) that Brownian motion conditioned on its endpoint is a Brownian bridge whose law does not depend on the drift (cited to Dudley 2002, Prop. 12.3.2, and Revuz-Yor, Ex. 3.16); (1) is a hypothesis of the statement on this page.

## Sources

- D. Fudenberg, P. Strack and T. Strzalecki, "Speed, accuracy, and the optimal timing of choices", *American Economic Review* 108(12) (2018), 3651–3684, <https://doi.org/10.1257/aer.20150742>, Section I.A (choice processes, $p(t)$, Definition 1), Section I.B (equations (1)–(2), footnote 13, Definition 2, Theorem 1). 3654–3656. The source writes the representation as $(\delta, \alpha, b)$ in Definition 2 and as $(\alpha, \delta, b)$ in Theorem 1; the page uses one order. The theorem's intuition in the source, eqs. (3)–(4), gives the odds of a correct choice at $t$ as $\exp(\delta b(t)/\alpha^2)$.
    - The continuity of $b$ and the continuous hitting densities are hypotheses the page adds; they make $p(t)$ defined at every $t > 0$.
