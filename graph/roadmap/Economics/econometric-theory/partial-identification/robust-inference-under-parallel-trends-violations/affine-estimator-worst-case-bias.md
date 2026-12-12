# Worst-case bias of an affine estimator under a trend restriction

In the [event-study setting](../parallel-trends-violations/event-study-decomposition.md), with target $\theta = l^{\top}\tau_{\mathrm{post}}$, a trend restriction $\Delta$ and $L_{\mathrm{post}} = (0, I_{\bar T})^{\top}$, an *affine estimator* of $\theta$ is a map $\hat\beta \mapsto a + v^{\top}\hat\beta$ given by a scalar $a$ and a vector $v \in \mathbb{R}^{\underline T + \bar T}$. Its *worst-case bias* over $\Delta$ is

$$
\bar b(a, v) = \sup_{\delta \in \Delta,\ \tau_{\mathrm{post}} \in \mathbb{R}^{\bar T}} \bigl| a + v^{\top}(\delta + L_{\mathrm{post}}\tau_{\mathrm{post}}) - l^{\top}\tau_{\mathrm{post}} \bigr| \in [0, \infty]. \qquad (17)
$$

It is the largest absolute difference between the estimator's value at the event-study parameter $\beta = \delta + L_{\mathrm{post}}\tau_{\mathrm{post}}$ and the target, over all parameters compatible with the restriction. Fixed-length confidence intervals $(a + v^{\top}\hat\beta) \pm \chi$ are built from this quantity.

## Depends on

- [Event-study causal decomposition and its identified set](../parallel-trends-violations/event-study-decomposition.md)

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>: Section 4.1, the affine estimator and the worst-case bias in equation (17).
