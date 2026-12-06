# Barren-plateau exponential gradient concentration on unitary 2-design circuits

For a parameterized $n$-qubit circuit $U(\boldsymbol{\theta}) = U_+ U_-$ where $U_-$ or $U_+$ forms a unitary $2$-design on $U(2^n)$, the cost gradient $\partial_{\theta_k} C(\boldsymbol{\theta})$ has zero mean and variance decaying exponentially in $n$.

Let $d = 2^n$ ($n \ge 1$), let $\rho_0$ be an initial density operator on $(\mathbb{C}^2)^{\otimes n}$, let $O$ be a Hermitian observable, and let $U(\boldsymbol{\theta}) = U_+(\boldsymbol{\theta}_+)\, U_-(\boldsymbol{\theta}_-)$ be a parameterized quantum circuit whose $k$-th gate $e^{-i\theta_k V_k}$ ($V_k$ Hermitian) lies at the boundary between $U_-$ and $U_+$ (so $\partial_{\theta_k} U(\boldsymbol{\theta}) = -i U_+ V_k U_-$) with independent random parameter distributions for $U_-$ and $U_+$.

**(1) Zero mean gradient.** (McClean–Boixo–Smelyanskiy–Babbush–Neven 2018) If either $U_-$ or $U_+$ forms a unitary $1$-design on $U(2^n)$, then

$$
\mathbb{E}_{\boldsymbol{\theta}}\!\left[\frac{\partial C(\boldsymbol{\theta})}{\partial \theta_k}\right] = 0.
$$

**(2) Exponentially vanishing gradient variance.** (McClean–Boixo–Smelyanskiy–Babbush–Neven, arXiv:1803.11173v1, main text and Appendix I) With $d = 2^n$, the source gives the following leading-order expressions for the gradient variance:

- if $U_+$ forms a unitary $2$-design and $U_-$ does not, $\operatorname{Var}[\partial_{\theta_k} C] = -\frac{\operatorname{Tr}(O^2)}{2^{2n}}\operatorname{Tr}\bigl\langle [V_k, U_- \rho_0 U_-^\dagger]^2 \bigr\rangle_{U_-}$;
- if $U_-$ forms a unitary $2$-design and $U_+$ does not, $\operatorname{Var}[\partial_{\theta_k} C] = -\frac{\operatorname{Tr}(\rho_0^2)}{2^{2n}}\operatorname{Tr}\bigl\langle [V_k, U_+^\dagger O U_+]^2 \bigr\rangle_{U_+}$;
- if both are unitary $2$-designs, $\operatorname{Var}[\partial_{\theta_k} C] = 2\operatorname{Tr}(O^2)\operatorname{Tr}(\rho_0^2)\Bigl(\frac{\operatorname{Tr}(V_k^2)}{2^{3n}} - \frac{\operatorname{Tr}(V_k)^2}{2^{4n}}\Bigr)$.

When $\|O\|$ and $\|V_k\|$ are bounded independently of $n$, the variance decays exponentially in $n$ in each case, so by Chebyshev's inequality $\Pr[|\partial_{\theta_k} C| \ge \delta] \le \operatorname{Var}[\partial_{\theta_k} C] / \delta^2$ decays exponentially in $n$ for every fixed $\delta > 0$.

## Proof sketch

Write $\partial_{\theta_k} C = i \operatorname{Tr}\bigl(U_+^\dagger O U_+ [U_- \rho_0 U_-^\dagger, V_k]\bigr)$. Because $M = [U_- \rho_0 U_-^\dagger, V_k]$ is traceless ($\operatorname{Tr}(M) = 0$) and anti-Hermitian, averaging over $U_+$ as a $1$-design gives $\mathbb{E}_{U_+}[\partial_{\theta_k} C] = \frac{i}{d}\operatorname{Tr}(O)\operatorname{Tr}(M) = 0$. Squaring and applying the $2$-design Weingarten formula over $U_+$ yields $\mathbb{E}_{U_+}[(\partial_{\theta_k} C)^2] = \frac{\operatorname{Tr}(O_0^2)}{d^2 - 1} \operatorname{Tr}(-M^2)$, where $\operatorname{Tr}(-M^2) \le 4\|V_{k,0}\|^2 \operatorname{Tr}(\rho_0^2) \le 4\|V_{k,0}\|^2$. Averaging $\operatorname{Tr}(-M^2) = 2\operatorname{Tr}((U_- \rho_0 U_-^\dagger)^2 V_{k,0}^2) - 2\operatorname{Tr}((U_- \rho_0 U_-^\dagger V_{k,0})^2)$ over $U_-$ as a $2$-design via the Weingarten formula evaluates $\mathbb{E}_{U_-}[\operatorname{Tr}(-M^2)] = \frac{2 d}{d^2 - 1} \operatorname{Tr}(V_{k,0}^2)(\operatorname{Tr}(\rho_0^2) - 1/d)$, yielding the exact closed form.

## Depends on

- [Parameterized quantum circuit cost landscape and parameter-shift rule](parameterized-quantum-circuit-and-parameter-shift-rule.md)
- [Unitary t-designs](unitary-t-designs-and-weingarten-integration.md)

## Proof depends on

- [Second-moment Weingarten formula for unitary 2-designs](second-moment-weingarten-formula-for-unitary-2-designs.md)

## Sources

- J. R. McClean, S. Boixo, V. N. Smelyanskiy, R. Babbush and H. Neven, *Barren plateaus in quantum neural network training landscapes*, arXiv:1803.11173v1 (2018), main text and Appendix I (the variance formulas cited here); published in Nature Commun. 9 (2018), 4812, whose Eqs. (7) and (16)–(18) state them with different normalization. <https://arxiv.org/abs/1803.11173v1>
