# Survival density is a uniformly integrable martingale

Let $(\Omega, \mathcal{F}, \mathbb{F} = (\mathcal{F}_t)_{t \ge 0}, P)$ be a filtered probability space satisfying the usual conditions, and let the default time $\tau : \Omega \to (0, \infty]$ be an $\mathbb{F}$-stopping time whose indicator $\mathbf{1}_{\{\tau \le t\}}$ has compensator $\int_0^{t \wedge \tau} \lambda_s \, ds$ for a non-negative adapted intensity $\lambda$, so that $M_t$ $= \mathbf{1}_{\{\tau \le t\}}$ $- \int_0^{t \wedge \tau} \lambda_s \, ds$ is a martingale. Assume $E[\exp(q \int_0^\vartheta \lambda_t \, dt)] < \infty$ for some non-random $\vartheta > 0$ and $q \ge 1$, and let $\Lambda_t = \exp(\int_0^t \lambda_s \, ds)$.

**Theorem.** Fix a non-random $T \le \vartheta$. The non-negative process $Z_t = \mathbf{1}_{\{\tau > t \wedge T\}} \Lambda_{t \wedge T}$ is a uniformly integrable martingale, strictly positive on $\{t < \tau\}$, with $E[\sup_{t \ge 0} Z_t^q] < \infty$.

*Proof of the moment bound and positivity.* $0 \le Z_t \le \Lambda_T \le \Lambda_\vartheta$, so $\sup_t Z_t^q \le \exp(q \int_0^\vartheta \lambda_s \, ds)$, which is integrable; positivity on $\{t < \tau\}$ holds because $\Lambda > 0$.

## Sources

- P. Collin-Dufresne, R. Goldstein and J. Hugonnier, “A general formula for valuing defaultable securities”, *Econometrica* 72(5) (2004), 1377–1407, <https://doi.org/10.1111/j.1468-0262.2004.00538.x>; published version hosted by the third author's laboratory: <https://www.epfl.ch/labs/sfi-jh/wp-content/uploads/2019/07/formula.pdf>: Appendix A, Lemma A.2, with its proof; the $q$-th moment bound is the one used in the proof of Proposition 1 (Appendix B).
