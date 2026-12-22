# Endogenous default with two-sided jumps

Consider the [structural model with double exponential jumps and endogenous default](structural-model-with-double-exponential-jumps-and-endogenous-default.md), with asset value $V$, debt principal $P$, retirement rate $m$, coupon rate $\rho$, tax rate $\kappa$, recovery fraction $\alpha$, firm value $v(V; V_B)$ and equity value $S(V; V_B)$.

Assume $r > 0$. For $\beta \in \{0, m\}$, the equation $G(x) = r + \beta$, with

$$
G(x) = -(r - \delta - \frac{1}{2}\sigma^2 - \lambda\xi) x + \frac{1}{2}\sigma^2 x^2 + \lambda\big( \frac{p_d \eta_d}{\eta_d - x} + \frac{p_u \eta_u}{\eta_u + x} - 1 \big) ,
$$

has exactly four real roots, two of which satisfy $0 < \gamma_{1,\beta} < \eta_d < \gamma_{2,\beta}$. Put

$$
c_{1,\beta} = \frac{\eta_d - \gamma_{1,\beta}}{\gamma_{2,\beta} - \gamma_{1,\beta}} \cdot \frac{\gamma_{2,\beta} + 1}{\eta_d + 1}, \quad
c_{2,\beta} = \frac{\gamma_{2,\beta} - \eta_d}{\gamma_{2,\beta} - \gamma_{1,\beta}} \cdot \frac{\gamma_{1,\beta} + 1}{\eta_d + 1}, \quad
d_{1,\beta} = \frac{\eta_d - \gamma_{1,\beta}}{\gamma_{2,\beta} - \gamma_{1,\beta}} \cdot \frac{\gamma_{2,\beta}}{\eta_d}, \quad
d_{2,\beta} = \frac{\gamma_{2,\beta} - \eta_d}{\gamma_{2,\beta} - \gamma_{1,\beta}} \cdot \frac{\gamma_{1,\beta}}{\eta_d},
$$

and

$$
\epsilon = \frac{\frac{\rho + m}{r + m}(d_{1,m}\gamma_{1,m} + d_{2,m}\gamma_{2,m}) - \frac{\kappa\rho}{r}(d_{1,0}\gamma_{1,0} + d_{2,0}\gamma_{2,0})}{(1 - \alpha)(c_{1,0}\gamma_{1,0} + c_{2,0}\gamma_{2,0}) + \alpha(c_{1,m}\gamma_{1,m} + c_{2,m}\gamma_{2,m}) + 1}.
$$

**Theorem.**

1. (Endogenous default.) Given the debt level $P$, if $\epsilon P < V$, then the barrier maximizing the equity value $S(V; V_B)$ subject to limited liability ($S(V'; V_B) \ge 0$ for all $V' \ge V_B$) is $V_B^* = \epsilon P$; otherwise it is optimal to default immediately. The optimal barrier satisfies the smooth-pasting condition $\partial_V S(V; V_B^*)|_{V = V_B^*} = 0$.
2. (Optimal capital structure.) With $V_B^* = \epsilon P$, the firm value $v(V; \epsilon P)$ is a concave function of $P \in (0, V/\epsilon)$, so there is a unique optimal debt level.
3. (Short-maturity spreads.) The credit spread $\nu(T) - r$ of a bond with maturity $T$ satisfies

    $$
    \lim_{T \to 0} (\nu(T) - r) = \lambda p_d \Big( \frac{V_B}{V} \Big)^{\eta_d} \Big[ 1 - \frac{\alpha V_B}{P} \cdot \frac{m + r}{m + \rho} \cdot \frac{\eta_d}{\eta_d + 1} \Big],
    $$

    which is strictly positive whenever there is downside jump risk, $\lambda p_d > 0$, under the recovery constraint $\frac{m + r}{m + \rho} \cdot \frac{\alpha V_B}{P} \le 1$.

Part 1 proves the smooth-pasting principle that Leland and Toft had conjectured, and part 3 shows that a structural model with downward jumps has non-zero short-term credit spreads, as reduced-form models do.

## Depends on

- [Structural model with double exponential jumps and endogenous default](structural-model-with-double-exponential-jumps-and-endogenous-default.md): the model, the values and the endogenous default barrier.

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): exchanging the Laplace transform in maturity and the expectation in Lemma 2.1 (Appendix A), where every integrand is non-negative, so no integrability hypothesis is needed.
- [The one-sided Laplace transform](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace.md): the Laplace transform of the bond price in maturity (Lemma 2.1).
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): the limit

    $$
    \lim_{T \to 0} E\big[ \frac{1}{T} \int_0^T e^{-r s} \, ds \cdot \mathbf{1}_{\{\tau \ge T\}} \big] = 1
    $$

    in part 3, for integrands bounded by $1$, applied along every sequence $T_k \downarrow 0$, which gives the limit as $T \to 0$ (Appendix C, (C.3)).

- The remaining steps use the prerequisites listed under Expansion.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–3, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- First-passage Laplace transforms of double exponential jump diffusions: the joint Laplace transform of the first time the asset value falls to a level below its start and of the overshoot, in terms of the roots $\gamma_{1,\beta}, \gamma_{2,\beta}$ (Kou and Wang 2003, used in Lemma 2.1).
- Memoryless overshoot of double exponential jumps: given that the level is crossed by a downward jump, the overshoot is exponential with rate $\eta_d$ and independent of the crossing time (used in parts 1 and 3).
- The smooth-pasting and concavity computations of parts 1 and 2 from the closed forms of Lemma 2.1, as a lemma of their own.

## Sources

- N. Chen and S. G. Kou, “Credit spreads, optimal capital structure, and implied volatility with endogenous default and jump risk”, *Mathematical Finance* 19(3) (2009), 343–378, <https://doi.org/10.1111/j.1467-9965.2009.00375.x>; published version hosted by the first author: <https://www1.se.cuhk.edu.hk/~nchenweb/Publications/credit5.pdf>: Section 2 (asset model (2.1), debt issuance (2.2), default payments and constraint (2.4), firm value and equity, the roots of $G$ and Lemma 2.1), Section 3.1 (problems (3.1)–(3.3); Theorem 3.1(a), the endogenous barrier $V_B^* = \epsilon P$ of part 1, with the smooth-pasting paragraph after it; Theorem 3.1(b), the concavity of $v(V; \epsilon P)$ in $P \in (0, V/\epsilon)$ of part 2; proofs in Appendix B) and Section 3.2.1 (Theorem 3.2, the short-maturity spread limit of part 3, with its positivity under (2.4); proof in Appendix C).
