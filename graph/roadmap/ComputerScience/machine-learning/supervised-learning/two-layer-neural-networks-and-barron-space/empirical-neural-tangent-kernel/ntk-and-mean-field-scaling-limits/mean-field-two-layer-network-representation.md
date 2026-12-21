# Mean-field representation of two-layer neural networks

Let $\Theta$ and $\mathcal X$ be measurable spaces of neuron parameters and inputs, respectively. Given a measure $\mu$ on $\Theta$ and a feature map $\Phi : \Theta \times \mathcal X \to \mathbb R$, the **mean-field network** has output

$$
f_\mu(x) = \int_\Theta \Phi(\theta,x)\,d\mu(\theta)
$$

at each $x \in \mathcal X$. This is the real Bochner integral, with value zero when $\theta \mapsto \Phi(\theta,x)$ is not $\mu$-integrable. The definition does not require $\mu$ to be a probability measure or $\Phi$ to be jointly measurable.

For example, take $\Theta = \mathbb R \times \mathbb R^d$ and $\mathcal X = \mathbb R^d$. A neuron with output weight $a$, input weights $w$ and activation $\sigma : \mathbb R \to \mathbb R$ has feature $\Phi((a,w),x) = a\sigma(\langle w,x\rangle)$.

## Remarks

Other pages state the related results:

- [Is Mean Field Representation](is-mean-field-representation.md) and [Is Mean Field Representation mean Field Network](is-mean-field-representation-mean-field.md) give the probability-measure formulation under almost-everywhere integrability with respect to an input measure.
- For width $m \ge 1$, see [Empirical law as an average of point masses](../../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/empirical-law-eq.md) and [Mean Field Network empirical Law](mean-field-network-empirical-law.md) for the $1/m$ scaling.
- [Mean Field Feature Moment](mean-field-feature-moment.md) and [Is Mean Field Admissible](is-mean-field-admissible.md) specify the domain for the squared-loss calculation. [Mean Field Risk](mean-field-risk.md), [Mean Field Potential](mean-field-potential.md) and [Mean Field Interaction](mean-field-interaction.md) define its terms. [Mean-field risk of two-layer networks](mean-field-representation.md) gives the integrability conditions, kernel symmetry, risk decomposition and convexity under mixtures.

For related notions, see [Barron norm](../../barron-norm.md) and [Wasserstein distance of order $p$](../../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md).

## Sources

- S. Mei, A. Montanari and P.-M. Nguyen, *A Mean Field View of the Landscape of Two-Layer Neural Networks*, [arXiv:1804.06561v2](https://arxiv.org/pdf/1804.06561v2) (2018), §§1 and 1.1, pp. 3–4, equations (1), (2), (4) and (5): the finite network, the neuron example with bias set to zero, and the risk and potentials. [Published version](https://doi.org/10.1073/pnas.1806579115), *PNAS* 115(33) (2018), E7665–E7671, §2 (not read; unverified).
- L. Chizat and F. Bach, [*On the Global Convergence of Gradient Descent for Over-parameterized Models using Optimal Transport*](https://proceedings.neurips.cc/paper_files/paper/2018/file/a1afc58c6ca9540d057299ec3016d726-Paper.pdf), *NeurIPS* 31 (2018), §§2.1 and 2.2, pp. 3–4, equations (3) and (4): the feature integral and its equal-weight particle form.

The general measurable spaces and the zero value outside the integrable case are conventions of this definition. The linked risk uses half the squared loss of Mei, Montanari and Nguyen (not read; unverified).
