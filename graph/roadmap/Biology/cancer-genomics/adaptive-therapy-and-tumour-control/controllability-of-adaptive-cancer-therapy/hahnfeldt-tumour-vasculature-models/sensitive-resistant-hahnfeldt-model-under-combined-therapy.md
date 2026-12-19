# Sensitive–resistant Hahnfeldt model under chemotherapy and anti-angiogenic therapy

**Model.** Drug-sensitive and drug-resistant tumour volumes $N_1, N_2$ and the vascular carrying capacity $K$ evolve as

$$\begin{aligned}
\dot N_1 &= -\lambda_1 N_1 \ln\frac{N_1 + N_2}{K} - \tau_1 N_1 + \tau_2 N_2 - \beta_1 N_1 u(t),\\
\dot N_2 &= -\lambda_2 N_2 \ln\frac{N_1 + N_2}{K} + \tau_1 N_1 - \tau_2 N_2,\\
\dot K &= -\mu K + b(N_1 + N_2) - d (N_1 + N_2)^{2/3} K - \beta K u(t) - \gamma K v(t),
\end{aligned}$$

with Gompertz proliferation rates $\lambda_1, \lambda_2$, mutation rates $\tau_1$ (to resistance) and $\tau_2$ (back to sensitivity), log-kill chemotherapy of sensitive cells at rate $\beta_1 u(t)$, vascular stimulation $b$ and inhibition $d$ by the tumour (Hahnfeldt et al.), endothelial death $\mu$, and vascular sensitivities $\beta, \gamma$ to the chemotherapeutic dose $u(t)$ and anti-angiogenic dose $v(t)$; here the [parameters](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/params.md) satisfy $\lambda_1, \lambda_2, \tau_1, \tau_2, b, d > 0$ and $\mu, \beta_1, \beta, \gamma \ge 0$, and $f$ denotes the [right-hand side](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/field.md) on states $x = (N_1, N_2, K)$. Then:

1. **Positive invariance.** For every $T$, bounds $U, V$, doses with $0 \le u(t) \le U$ and $0 \le v(t) \le V$ for $0 \le t < T$, and solution $x$ of $\dot x(t) = f(u(t), v(t), x(t))$ at every $0 \le t < T$ with $N_1(0), N_2(0), K(0) > 0$, the coordinates of $x(t)$ are positive for $0 \le t < T$.
2. **Global existence.** For doses $u, v$ continuous on $\mathbb{R}$ and nonnegative on $[0, \infty)$, every initial state with $N_1(0), N_2(0), K(0) > 0$ starts a solution, differentiable at every $t \ge 0$, with positive coordinates for all $t \ge 0$.

**Steady state under constant doses** $u, v \ge 0$. Let $A = \lambda_1\tau_1$, $B = \lambda_2\tau_1 - \lambda_1\tau_2 + \beta_1\lambda_2 u$, $C = -\lambda_2\tau_2$, $\Delta = B^2 - 4AC$ ([$A$](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/quad-a.md), [$B$](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/quad-b.md), [$C$](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/quad-c.md), [$\Delta$](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/disc.md)),

$$
R = \frac{\sqrt\Delta - B}{2A}, \qquad \alpha = \frac{\tau_1 R - \tau_2}{\lambda_2}
$$

([$R$](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/ratio.md), [$\alpha$](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/log-ratio.md)), the [margin](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/margin.md) $m = b e^{\alpha} - \mu - \beta u - \gamma v$, the [capacity](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/capacity.md) $\bar K$ and the [steady state](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/steady-state.md) $(\bar N_1, \bar N_2, \bar K)$. Then:

- $\Delta > 0$ and $R > 0$;
- there is exactly one steady state with $N_1, N_2, K > 0$ if and only if $m > 0$; every steady state with $N_1, N_2, K > 0$ has $m > 0$ and equals $(\bar N_1, \bar N_2, \bar K)$, so there is none when $m \le 0$;
- when $m > 0$, $(\bar N_1, \bar N_2, \bar K)$ has positive coordinates, $f(u, v, (\bar N_1, \bar N_2, \bar K)) = 0$, $\bar N_1 = R \bar N_2$, $\bar N_1 + \bar N_2 = \bar K e^{\alpha}$ and

    $$
    \bar K = \frac{m^{3/2}}{d^{3/2} e^{\alpha}} ;
    $$

- when $m > 0$, the characteristic polynomial of the [Jacobian](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/jacobian.md) of $f$ at $(\bar N_1, \bar N_2, \bar K)$ is $x^3 + a_2 x^2 + a_1 x + a_0$ with $a_2 > 0$, $a_0 > 0$, $a_0 < a_2 a_1$ and

    $$
    a_0 = \frac{2 d\, \bar K^{2/3} e^{2\alpha/3} \big(\lambda_1\tau_1 R^2 + \lambda_2\tau_2\big)}{3R} ;
    $$

- when $m > 0$, $(\bar N_1, \bar N_2, \bar K)$ is locally exponentially stable: there are $\delta, C, r > 0$ such that every initial state within sup-distance $\delta$ of it starts a solution defined for all $t \ge 0$, and every such solution $x$ satisfies $\lVert x(t) - (\bar N_1, \bar N_2, \bar K) \rVert \le C e^{-rt} \lVert x(0) - (\bar N_1, \bar N_2, \bar K) \rVert$ for $t \ge 0$.

In particular the existence condition $m > 0$ alone guarantees stability.

## Remarks

The source's claims beyond the statement above. Bodzioch, Bajger and Foryś state (Appendix, Proposition 4): "Let us now assume that the positive steady state of System (1) exists. Then, it is locally stable if (7) … and unstable for the inverse inequality." Their condition (7) is

$$
b\big(\bar K e^{\alpha} - 1\big) + \tfrac{2}{3}\, d \sqrt[3]{\bar K^{2} e^{-\alpha}} > 0 .
$$

Their Jacobian prints the derivatives of $\dot N_1, \dot N_2$ in $K$ as $\frac{\lambda_i N_i}{N_1 + N_2} \cdot \frac{1}{K}$; the derivatives are $\lambda_i N_i / K$. The stability claim and the value of $a_0$ above are derived with these corrected entries, and with them [the Jacobian is Hurwitz at every positive steady state](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/is-hurwitz-jacobian.md). So the source's instability claim for the inverse of (7) does not hold for this model. The source's sufficient condition (8) of Proposition 5 is on the page [a sufficient condition for existence and stability](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/steady-state-of-d-lt-margin.md).

## Expansion

At a positive steady state, adding the tumour equations gives $\ln\frac{N_1+N_2}{K} = -\beta_1 u N_1/(\lambda_1 N_1 + \lambda_2 N_2)$, and substituting into the $N_2$ equation yields $\beta_1\lambda_2 u N_1 N_2 + (\lambda_1 N_1 + \lambda_2 N_2)(\tau_1 N_1 - \tau_2 N_2) = 0$, a quadratic $Ax^2 + Bx + C = 0$ in $x = N_1/N_2$; since $AC < 0$ it has exactly one positive root $R$. The $N_2$ equation then fixes $\ln\frac{N_1 + N_2}{K} = \alpha$, and the $K$ equation, with $N_1 + N_2 = K e^\alpha$, gives $b e^\alpha - \mu - \beta u - \gamma v = d K^{2/3} e^{2\alpha/3}$. Stability follows from Routh–Hurwitz applied to the cubic characteristic polynomial. The tumour relation gives $\alpha = -\beta_1 u R/(\lambda_1 R + \lambda_2) \le 0$; put $D = d \bar K^{2/3} e^{-\alpha/3} = b - (\mu + \beta u + \gamma v) e^{-\alpha} \in (0, b]$. The Jacobian has negative diagonal, so $a_2 > 0$; its constant term is $a_0 = \tfrac23 D e^{\alpha} (\lambda_1\tau_1 R^2 + \lambda_2\tau_2)/R > 0$; and after eliminating $\tau_2$ and $\beta_1 u$ with the steady-state relations and writing $b = D + w$ with $w \ge 0$, the numerator of $a_2 a_1 - a_0$ is a polynomial with only nonnegative coefficients in $R, \lambda_1, \lambda_2, \tau_1, -\alpha, e^{\alpha}, D, w$, hence positive. Since resistant cells are untouched by $u$, higher chemotherapy doses do not shift the steady-state composition toward sensitivity ([$R$ does not increase in $u$](../../../branching-and-phenotype-structured-tumour-models/phenotypic-switching-in-tumours/ratio-antitone.md)), which motivates comparing continuous, metronomic and anti-angiogenic-first schedules.

## Sources

- M. Bodzioch, P. Bajger, U. Foryś, "Angiogenesis and chemotherapy resistance: optimizing chemotherapy scheduling using mathematical modeling", Journal of Cancer Research and Clinical Oncology 147 (2021) 2281–2299, Model (System (1), Table 1) and Appendix (Propositions 1–5 with proofs, equations (2)–(8)), <https://doi.org/10.1007/s00432-021-03657-9>.
- P. Hahnfeldt, D. Panigrahy, J. Folkman, L. Hlatky, "Tumor development under angiogenic signaling: a dynamical theory of tumor growth, treatment response, and postvascular dormancy", Cancer Research 59 (1999) 4770–4775.
