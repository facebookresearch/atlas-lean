# Values of a measurable policy in an episodic MDP with a measurable state space

Let $(\mathcal{S}, \mathcal{A}, H, \mathbb{P}, r)$ be an episodic MDP as in the setting of [Linear MDP](linear-mdp.md): measurable spaces $\mathcal{S}$ and $\mathcal{A}$, transition kernels $\mathbb{P}_h(\cdot \mid x, a)$ that are
measurable in $(x, a)$, and measurable rewards $r_h \colon \mathcal{S} \times \mathcal{A} \to [0, 1]$. Let $\pi \colon \mathcal{S} \times [H] \to \mathcal{A}$ be a policy such that each map $x \mapsto \pi(x, h)$ is measurable. Put
$V_{H+1} \equiv 0$ and, for $h = H, \dots, 1$,

$$
Q_h(x, a) = r_h(x, a) + \int_{\mathcal{S}} V_{h+1}(x')\, \mathbb{P}_h(dx' \mid x, a), \qquad V_h(x) = Q_h(x, \pi(x, h)) .
$$

1. Each $Q_h$ is a measurable function on $\mathcal{S} \times \mathcal{A}$ and each $V_h$ a measurable function on $\mathcal{S}$, with values in $[0, H - h + 1]$; in particular the integrals are defined.
2. For every $x$, $V_h(x) = \mathbb{E}\bigl[\sum_{h'=h}^{H} r_{h'}(x_{h'}, \pi(x_{h'}, h'))\bigr]$, where $x_h = x$ and $x_{h'+1}$ is drawn from $\mathbb{P}_{h'}(\cdot \mid x_{h'}, \pi(x_{h'}, h'))$ given $x_h, \dots, x_{h'}$.

So $V_h$ is the value $V^\pi_h$ of $\pi$, and $Q^\pi_h = r_h + \mathbb{P}_h V^\pi_{h+1}$ is defined and measurable.

## Depends on

- [Linear MDP](linear-mdp.md), for the setting

## Proof depends on

- [Measurability of a parameter-dependent kernel integral](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md), for the measurability of integrals against a kernel
- [Joint measure of a measure and a kernel](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measure-kernel-product.md), for the law of the trajectory
- [Tonelli's theorem for a measure and a kernel](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/lintegral-comp-prod.md), for the iterated integral

## Expansion

A good expansion adds randomized and history-dependent policies, and the existence of the law of the whole trajectory as a measure on the product space.

## Sources

- The result is derived here.
