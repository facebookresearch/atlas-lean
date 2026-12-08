# Mutual information of a linear Gaussian sensory channel with input and output noise

For a linear sensory filter operating on a Gaussian stimulus corrupted by independent Gaussian photoreceptor input noise and downstream neural output noise, the transmitted mutual information has a closed-form log-determinant ratio.

**Theorem.** Let \(d,m\) be arbitrary natural numbers, including zero. All random vectors below are measurable on one probability space with probability measure \(\mu\). Let \(S \sim \mathcal{N}(0, \Sigma_S)\) be a centered \(\mathbb{R}^d\)-valued Gaussian stimulus (\(\Sigma_S \succeq 0\)), and consider the linear neural channel

\[
Y = K(S + \eta_{\mathrm{in}}) + \eta_{\mathrm{out}},
\]

where \(K \in \mathbb{R}^{m \times d}\) is a linear receptive-field filter matrix and \(\eta_{\mathrm{in}} \sim \mathcal{N}(0, \Sigma_{\mathrm{in}})\) (\(\Sigma_{\mathrm{in}} \succeq 0\)) and \(\eta_{\mathrm{out}} \sim \mathcal{N}(0, \Sigma_{\mathrm{out}})\) (\(\Sigma_{\mathrm{out}} \succ 0\)), with \(S\), \(\eta_{\mathrm{in}}\) and \(\eta_{\mathrm{out}}\) mutually independent. Mutual independence is encoded by independence of the two noises and independence of \(S\) from their joint pair. Write \(\Sigma_Y\) for the total output covariance and \(\Sigma_{Y \mid S}\) for the conditional noise covariance:

\[
\Sigma_Y = K(\Sigma_S + \Sigma_{\mathrm{in}})K^\top + \Sigma_{\mathrm{out}}, \qquad \Sigma_{Y \mid S} = K\Sigma_{\mathrm{in}}K^\top + \Sigma_{\mathrm{out}}.
\]

The output has law \(\mathcal{N}(0,\Sigma_Y)\), and its coordinate covariances equal the entries of \(\Sigma_Y\). Writing \(R=\Sigma_{Y\mid S}\) and \(Q(s)\) for a conditional distribution of \(Y\) given \(S=s\), for almost every \(s\) under the law of \(S\), \(Q(s)=\mathcal{N}(Ks,R)\) and its coordinate covariances equal the entries of \(R\). Both matrices are symmetric positive definite and have strictly positive determinants.

The output law and almost every conditional law are absolutely continuous with respect to Lebesgue measure. Let \(p_Y\) and \(p_{Y\mid S}(s,\cdot)\) be the real-valued Radon–Nikodym densities. The functions \(p_Y\ln p_Y\) and, for almost every \(s\), \(p_{Y\mid S}(s,\cdot)\ln p_{Y\mid S}(s,\cdot)\) are Lebesgue integrable. Differential entropy is \(h(p)=-\int p\ln p\) in nats, with \(0\ln 0=0\); the integral convention gives zero when the integrand is not integrable. Conditional entropy is \(h(Y\mid S)=\int h(p_{Y\mid S}(s,\cdot))\,d(\mu\mathbin{.\mathrm{map}}S)(s)\), and this integrand is integrable. The Gaussian entropy formulas are

\[
h(Y)=\frac{m\ln(2\pi e)+\ln\det\Sigma_Y}{2},\qquad
h(Y\mid S)=\frac{m\ln(2\pi e)+\ln\det R}{2}.
\]

The mutual information, in nats, is

\[
I(S; Y) = h(Y) - h(Y \mid S) = \frac{1}{2}\ln\frac{\det\bigl(K(\Sigma_S + \Sigma_{\mathrm{in}})K^\top + \Sigma_{\mathrm{out}}\bigr)}{\det\bigl(K\Sigma_{\mathrm{in}}K^\top + \Sigma_{\mathrm{out}}\bigr)}.
\]

Mutual information is finite, and multiplying the mutual information in bits by \(\ln 2\) gives the displayed value.

**Derivation.** Set the effective additive noise vector \(Z = K\eta_{\mathrm{in}} + \eta_{\mathrm{out}}\). Because \(\eta_{\mathrm{in}}\) and \(\eta_{\mathrm{out}}\) are independent centered Gaussians independent of \(S\), \(Z \sim \mathcal{N}(0, R)\) with \(R = K\Sigma_{\mathrm{in}}K^\top + \Sigma_{\mathrm{out}} \succ 0\), \(Z\) is independent of \(S\), and \(Y = K S + Z\). Applying the Gaussian-input linear Gaussian channel mutual-information theorem with channel matrix \(K\), input covariance \(\Sigma_S\), and noise covariance \(R\), and converting from bits to nats by multiplying by \(\ln 2\), yields the stated identity immediately.

## Expansion

Statement prerequisites:

- [Mutual information of the Gaussian-input linear Gaussian channel](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md)

Proof prerequisites:

- [Mutual information of the Gaussian-input linear Gaussian channel](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md)

## Sources

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, Ch. 9. <https://doi.org/10.1002/047174882X>
- J. J. Atick and A. N. Redlich, "Towards a theory of early visual processing," *Neural Computation* 2(3) (1990), 308–320. <https://doi.org/10.1162/neco.1990.2.3.308>
