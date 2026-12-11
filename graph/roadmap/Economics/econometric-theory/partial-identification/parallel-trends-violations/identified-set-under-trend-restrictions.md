# Identified set under restricted violations of parallel trends

Let $\beta \in \mathbb{R}^{\underline T + \bar T}$, a target vector $l \in \mathbb{R}^{\bar T}$ and a trend restriction $\Delta$ be given, with the [identified set](event-study-decomposition.md) $\mathcal{S}(\beta, \Delta)$ of $\theta = l^{\top}\tau_{\mathrm{post}}$, and let

$$
F(\beta, \Delta) = \{\delta \in \Delta : \delta_{\mathrm{pre}} = \beta_{\mathrm{pre}}\}
$$

be the admissible trend differences that agree with the identified pre-treatment coefficients.

**Theorem.**

1. $$
    \mathcal{S}(\beta, \Delta) = \{\, l^{\top}\beta_{\mathrm{post}} - l^{\top}\delta_{\mathrm{post}} : \delta \in F(\beta, \Delta) \,\}.
    $$

    In particular $\mathcal{S}(\beta, \Delta)$ is empty exactly when $F(\beta, \Delta)$ is.

2. If $\Delta = \bigcup_{k=1}^{K} \Delta_k$ is a finite union, then

    $$
    \mathcal{S}(\beta, \Delta) = \bigcup_{k=1}^{K} \mathcal{S}(\beta, \Delta_k).
    $$

3. If $\Delta$ is closed and convex, $F(\beta, \Delta)$ is nonempty, and the linear function $\delta \mapsto l^{\top}\delta_{\mathrm{post}}$ attains on $F(\beta, \Delta)$ a maximum $b_{\max}(\beta_{\mathrm{pre}}, \Delta)$ and a minimum $b_{\min}(\beta_{\mathrm{pre}}, \Delta)$, then

    $$
    \mathcal{S}(\beta, \Delta) = \bigl[\, l^{\top}\beta_{\mathrm{post}} - b_{\max}(\beta_{\mathrm{pre}}, \Delta),\ l^{\top}\beta_{\mathrm{post}} - b_{\min}(\beta_{\mathrm{pre}}, \Delta) \,\bigr].
    $$

The source states part 3 for closed convex $\Delta$, writing the endpoints as the maximum and minimum of these two linear programs; the hypotheses that the feasible set is nonempty and that both optima are attained make explicit what that formula presupposes.

**Proof.** If $\theta \in \mathcal{S}(\beta, \Delta)$ with witnesses $\delta$ and $\tau_{\mathrm{post}}$, the pre-treatment block of $\beta = \delta + (0, \tau_{\mathrm{post}})$ gives $\delta_{\mathrm{pre}} = \beta_{\mathrm{pre}}$ and the post-treatment block gives $\tau_{\mathrm{post}} = \beta_{\mathrm{post}} - \delta_{\mathrm{post}}$, so

$$
\theta = l^{\top}\beta_{\mathrm{post}} - l^{\top}\delta_{\mathrm{post}}
$$

with $\delta \in F(\beta, \Delta)$. Conversely, for $\delta \in F(\beta, \Delta)$ the vector $\tau_{\mathrm{post}} = \beta_{\mathrm{post}} - \delta_{\mathrm{post}}$ witnesses

$$
l^{\top}\beta_{\mathrm{post}} - l^{\top}\delta_{\mathrm{post}} \in \mathcal{S}(\beta, \Delta).
$$

This is part 1, and part 2 follows from it because $F(\beta, \bigcup_k \Delta_k) = \bigcup_k F(\beta, \Delta_k)$. For part 3, $F(\beta, \Delta)$ is convex because $\Delta$ is and the constraint $\delta_{\mathrm{pre}} = \beta_{\mathrm{pre}}$ is affine. Every value of $\delta \mapsto l^{\top}\delta_{\mathrm{post}}$ on $F(\beta, \Delta)$ lies in $[b_{\min}, b_{\max}]$, and both endpoints are attained, say at $\delta^-$ and $\delta^+$; for $t \in [0, 1]$ the point $(1-t)\delta^- + t\delta^+$ lies in $F(\beta, \Delta)$ and, by linearity, has value $(1-t)b_{\min} + t b_{\max}$. So the set of values is exactly $[b_{\min}, b_{\max}]$, and part 1 reflects it onto the stated interval.

## Depends on

- [Event-study causal decomposition and its identified set](event-study-decomposition.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof above is complete and uses only the definitions and linearity.

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>: Section 2.3, Lemma 2.1 with equations (5)–(6) and its proof, and equation (7) (finite unions).
