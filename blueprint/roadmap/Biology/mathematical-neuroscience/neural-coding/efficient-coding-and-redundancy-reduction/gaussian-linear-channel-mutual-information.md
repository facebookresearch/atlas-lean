# Mutual information of a linear Gaussian sensory channel with input and output noise

For a linear sensory filter operating on a Gaussian stimulus corrupted by independent Gaussian photoreceptor input noise and downstream neural output noise, the transmitted mutual information has a closed-form log-determinant ratio.

**Theorem.** Let $S \sim \mathcal{N}(0, \Sigma_S)$ be a centered $\mathbb{R}^d$-valued Gaussian stimulus ($\Sigma_S \succeq 0$), and consider the linear neural channel

$$
Y = K(S + \eta_{\mathrm{in}}) + \eta_{\mathrm{out}},
$$

where $K \in \mathbb{R}^{m \times d}$ is a linear receptive-field filter matrix and $\eta_{\mathrm{in}} \sim \mathcal{N}(0, \Sigma_{\mathrm{in}})$ ($\Sigma_{\mathrm{in}} \succeq 0$) and $\eta_{\mathrm{out}} \sim \mathcal{N}(0, \Sigma_{\mathrm{out}})$ ($\Sigma_{\mathrm{out}} \succ 0$), with $S$, $\eta_{\mathrm{in}}$ and $\eta_{\mathrm{out}}$ mutually independent. Write $\Sigma_Y$ for the total output covariance and $\Sigma_{Y \mid S}$ for the conditional noise covariance:

$$
\Sigma_Y = K(\Sigma_S + \Sigma_{\mathrm{in}})K^\top + \Sigma_{\mathrm{out}}, \qquad \Sigma_{Y \mid S} = K\Sigma_{\mathrm{in}}K^\top + \Sigma_{\mathrm{out}}.
$$

Both matrices are symmetric positive definite, and the mutual information is

$$
I(S; Y) = h(Y) - h(Y \mid S) = \frac{1}{2}\ln\frac{\det\bigl(K(\Sigma_S + \Sigma_{\mathrm{in}})K^\top + \Sigma_{\mathrm{out}}\bigr)}{\det\bigl(K\Sigma_{\mathrm{in}}K^\top + \Sigma_{\mathrm{out}}\bigr)}.
$$

**Derivation.** Set the effective additive noise vector $Z = K\eta_{\mathrm{in}} + \eta_{\mathrm{out}}$. Because $\eta_{\mathrm{in}}$ and $\eta_{\mathrm{out}}$ are independent centered Gaussians independent of $S$, $Z \sim \mathcal{N}(0, R)$ with $R = K\Sigma_{\mathrm{in}}K^\top + \Sigma_{\mathrm{out}} \succ 0$, and $Y = K S + Z$. Applying the Gaussian-input linear Gaussian channel mutual-information theorem with channel matrix $K$, input covariance $\Sigma_S$, and noise covariance $R$, and converting from bits to nats by multiplying by $\ln 2$, yields the stated identity immediately.

## Depends on

- [Mutual information of the Gaussian-input linear Gaussian channel](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md)

## Proof depends on

- [Mutual information of the Gaussian-input linear Gaussian channel](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md)

## Sources

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, Ch. 9. <https://doi.org/10.1002/047174882X>
- J. J. Atick and A. N. Redlich, "Towards a theory of early visual processing," *Neural Computation* 2(3) (1990), 308–320. <https://doi.org/10.1162/neco.1990.2.3.308>
