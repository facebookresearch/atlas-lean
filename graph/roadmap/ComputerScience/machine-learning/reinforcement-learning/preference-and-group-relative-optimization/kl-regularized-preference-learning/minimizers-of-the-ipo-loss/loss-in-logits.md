# The IPO loss in logit coordinates

Fix a context and a finite action set $Y$. Let the behavior and reference policies $\mu$ and $\pi_{\mathrm{ref}}$ have common support $J$, and let $\tau>0$. Write $p_y=\mathbb E_{z\sim\mu}[p^*(y\succ z)]$ for the mean preference probability against $\mu$. For logits $s\colon J\to\mathbb R$, let $\pi_s$ be the [softmax policy](../../../natural-policy-gradient/softmax.md) on $J$: it assigns $e^{s(y)}/\sum_{z\in J}e^{s(z)}$ to $y\in J$ and zero to actions outside $J$.

The [IPO root-finding loss](../identity-preference-optimization-loss.md) of this policy is

$$
L(\pi_s)=\sum_{y,z\in J}\mu(y)\mu(z)
\left(\frac{p_y-p_z}{\tau}-(s(y)-s(z))-
\log\frac{\pi_{\mathrm{ref}}(z)}{\pi_{\mathrm{ref}}(y)}\right)^2.
$$

## Depends on

- [Identity preference optimization loss](../identity-preference-optimization-loss.md)
- [Softmax policy](../../../natural-policy-gradient/softmax.md)

## Proof depends on

None.

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §5.1, proof of Theorem 2, equation (14).
