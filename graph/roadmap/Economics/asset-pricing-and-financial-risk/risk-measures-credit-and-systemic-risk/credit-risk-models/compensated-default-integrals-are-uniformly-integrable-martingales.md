# Compensated default integrals are uniformly integrable martingales

Let $(\Omega, \mathcal{F}, \mathbb{F} = (\mathcal{F}_t)_{t \ge 0}, P)$ be a filtered probability space satisfying the usual conditions, and let the default time $\tau : \Omega \to (0, \infty]$ be an $\mathbb{F}$-stopping time whose indicator $\mathbf{1}_{\{\tau \le t\}}$ has compensator $\int_0^{t \wedge \tau} \lambda_s \, ds$ for a strictly positive adapted intensity $\lambda$, so that $M_t$ $= \mathbf{1}_{\{\tau \le t\}}$ $- \int_0^{t \wedge \tau} \lambda_s \, ds$ is a martingale.

**Theorem.** Let $R$ be a predictable process with $E[\sup_{t \ge 0} |R_t|^p] < \infty$ for some $p \in [1, \infty)$. Then

$$
I_t(R) = \int_0^t R_s \, dM_s = R_\tau \mathbf{1}_{\{\tau \le t\}} - \int_0^{\tau \wedge t} R_s \lambda_s \, ds
$$

is a uniformly integrable martingale.

*Formalization note.* The Lean statement fixes these conventions. The filtration is complete and right-continuous, the intensity is progressively measurable with Lebesgue-integrable paths on every finite interval, and $M$ is assumed to be a martingale. Time integrals are taken in real time, and $\int_0^t R_s\,dM_s$ is defined pathwise as the integral of $R$ over $(0,t]$ against the Stieltjes signed measure of the stopped path $u \mapsto M_{\min(u^+,t)}$, which the statement shows has bounded variation and assigns $M_b - M_a$ to $(a,b]$. The process $R$ is strongly predictable, $p$ is a finite real number at least 1, and the supremum in the moment condition is assumed almost surely measurable. The conclusion holds almost surely simultaneously for every $t$, including both integrability conditions, and uniform integrability is at exponent 1. On $\{\tau = \infty\}$, $R_\tau$ is $R_0$.

## Sources

- P. Collin-Dufresne, R. Goldstein and J. Hugonnier, “A general formula for valuing defaultable securities”, *Econometrica* 72(5) (2004), 1377–1407, <https://doi.org/10.1111/j.1468-0262.2004.00538.x>; published version hosted by the third author's laboratory: <https://www.epfl.ch/labs/sfi-jh/wp-content/uploads/2019/07/formula.pdf>: Appendix A, Lemma A.1, with its proof.
