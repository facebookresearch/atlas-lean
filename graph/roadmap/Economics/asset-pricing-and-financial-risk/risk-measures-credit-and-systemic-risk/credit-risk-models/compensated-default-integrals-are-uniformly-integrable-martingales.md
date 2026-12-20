# Compensated default integrals are uniformly integrable martingales

Let $(\Omega, \mathcal{F}, \mathbb{F} = (\mathcal{F}_t)_{t \ge 0}, P)$ be a filtered probability space satisfying the usual conditions (completeness and right-continuity), and let the default time $\tau : \Omega \to (0, \infty]$ be an $\mathbb{F}$-stopping time whose indicator $\mathbf{1}_{\{\tau \le t\}}$ has compensator $\int_0^{t \wedge \tau} \lambda_s \, ds$ for a strictly positive progressively measurable, hence adapted, real intensity $\lambda$. Require each intensity path to be Lebesgue-integrable on every finite interval $[0,t]$, making explicit the finite-compensator convention, so that $M_t$ $= \mathbf{1}_{\{\tau \le t\}}$ $- \int_0^{t \wedge \tau} \lambda_s \, ds$ is a martingale.

Time is indexed by $\mathbb{R}_{\ge 0}$. Time integrals are real Bochner interval integrals, with processes extended to negative real times by evaluation at $s^+=\max(s,0)$. For each horizon $t$, let $\mu_t$ be the bounded-variation Stieltjes signed measure associated to the real extension $u\mapsto M_{\min(u^+,t)}$, using zero if this extension does not have bounded variation. Under the hypotheses, every such extension has bounded variation and $\mu_t((a,b])=M_b-M_a$ for $0\le a\le b\le t$. Define the finite-variation stochastic integral independently by $\int_0^t R_s\,dM_s=\int_{(0,t]}R_{s^+}\,d\mu_t$, using the vector-measure integral with real scalar multiplication. This interval convention excludes time zero, where $M_0=0$. On $\{\tau=\infty\}$, put $R_\tau=R_0$; its indicator factor is zero.

**Theorem.** Let $R$ be a real strongly predictable process with $E[\sup_{t \ge 0} |R_t|^p] < \infty$ for some finite real $p \in [1, \infty)$, where the extended-real supremum is almost surely measurable. Then, almost surely simultaneously for every $t\ge0$, $R$ is integrable against the variation of $\mu_t$ on $(0,t]$, the weighted drift is integrable on $[0,\tau\wedge t]$, and

$$
I_t(R) = \int_0^t R_s \, dM_s = R_\tau \mathbf{1}_{\{\tau \le t\}} - \int_0^{\tau \wedge t} R_s \lambda_s \, ds
$$

is a uniformly integrable martingale.

## Sources

- P. Collin-Dufresne, R. Goldstein and J. Hugonnier, “A general formula for valuing defaultable securities”, *Econometrica* 72(5) (2004), 1377–1407, <https://doi.org/10.1111/j.1468-0262.2004.00538.x>; published version hosted by the third author's laboratory: <https://www.epfl.ch/labs/sfi-jh/wp-content/uploads/2019/07/formula.pdf>: Appendix A, Lemma A.1, with its proof.
