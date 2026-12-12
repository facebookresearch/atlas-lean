# The Butler–Volmer current is a smooth increasing bijection

Fix the exchange current density $j_0>0$, anodic and cathodic transfer coefficients
$\alpha_a,\alpha_c>0$, a positive integer electron count $n$, absolute temperature
$T>0$, Faraday constant $F>0$ and gas constant $R>0$. Put $f=F/(RT)$. All these
parameters are independent of the activation overpotential $\eta$. The coefficients
need not be equal or sum to one.

For every $\eta\in\mathbb R$, take the oxidation-positive
[Butler–Volmer current density](butler-volmer-equation.md)

$$
j(\eta)=j_0\bigl(e^{\alpha_a n f\eta}-e^{-\alpha_c n f\eta}\bigr).
$$

Then $j:\mathbb R\to\mathbb R$ is infinitely differentiable and strictly increasing,
with $j(0)=0$ and

$$
\lim_{\eta\to-\infty}j(\eta)=-\infty,\qquad
\lim_{\eta\to+\infty}j(\eta)=+\infty.
$$

It is a bijection. For every $J\in\mathbb R$ there is exactly one real $\eta$
with $j(\eta)=J$, and that solution satisfies

$$
\eta<0\iff J<0,\qquad \eta=0\iff J=0,\qquad \eta>0\iff J>0.
$$

## Context

This is a property of the fixed model on the whole real line, not a claim about
the range of currents attainable at a physical electrode. For equal coefficients
there is an [explicit inverse](symmetric-butler-volmer-inverse.md).

## Proof sketch

The current is a combination of exponentials of affine functions of $\eta$, so [the smoothness of the exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/cont-diff-exp.md) makes it infinitely differentiable. Its derivative $j_0nf\bigl(\alpha_a e^{\alpha_a nf\eta}+\alpha_c e^{-\alpha_c nf\eta}\bigr)$ is positive, so by the [mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) it is strictly increasing. Moreover $j(\eta)\ge j_0\bigl(e^{\alpha_a nf\eta}-1\bigr)$ for $\eta\ge0$ and $j(\eta)\le j_0\bigl(1-e^{-\alpha_c nf\eta}\bigr)$ for $\eta\le0$, so the [growth of the exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/tendsto-exp-at-top.md) gives both limits, and the [intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md) gives surjectivity. The signs follow from $j(0)=0$ and strict increase.

## Sources

- M. Z. Bazant, *Theory of Chemical Kinetics and Charge Transfer based on Nonequilibrium Thermodynamics*, [arXiv:1208.1587v5](https://arxiv.org/pdf/1208.1587v5#page=5) (2013), p. 5, Eq. (27). This gives the reduction-positive current per site, not the bijection. The [equation page](butler-volmer-equation.md) specifies the change of sign and normalization. The independent-coefficient result concerns the mathematical law, not the single-step parametrization following Eq. (27).
- E. R. Cohen et al., [*Quantities, Units and Symbols in Physical Chemistry*](https://iupac.org/wp-content/uploads/2019/05/IUPAC-GB3-2012-2ndPrinting-PDFsearchable.pdf#page=85), 3rd ed., IUPAC (2007), §2.13, pp. 71–72, notes 15 and 22–25: electron count, sign and density conventions, overpotential and transfer coefficients. Note 25 takes complementary coefficients.
- ATLAS, [Butler–Volmer electrode kinetics](https://github.com/facebookresearch/atlas-lean/blob/2c163d1726640a0c4d5b9d63562abacdad0382d8/library/Domains/Chemistry/Kinetics/ButlerVolmer.lean#L79-L143), `netCurrentDensity_zero`, `hasDerivAt_netCurrentDensity`, `strictMono_netCurrentDensity` and the three sign equivalences. These give the equilibrium value, derivative, strict increase and signs, not the limits or surjectivity.
- Mathlib, [`Real.tendsto_exp_atTop`](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/tendsto-exp-at-top.md) for the growing branch on each half-line, and [`Continuous.surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/IntermediateValue.lean#L745-L750) for the implication from continuity and the two limits to surjectivity. The [electrode kinetics overview](README.md) gives the bounds for this model.
