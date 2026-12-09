# Tumour non-extinction under innate immunity

This page concerns the long-time behaviour of a phenotype-structured tumour-immune model without treatment, in the innate, non-adaptive case. It asks which condition on the model functions prevents the immune response from eradicating the tumour, so that only a concentrated limit remains.

**Model.** Tumour cells $n(t,x)$ carry a malignancy trait $x \in [0,1]$. Effector lymphocytes (activated NK and competent T cells) $\ell(t,y)$ and naïve or inactive lymphocytes $p(t,y)$ carry an anti-tumour aggressiveness trait $y \in [0,1]$. Without treatment (or with a constant checkpoint-inhibitor dose absorbed into $\nu$), in the innate, non-adaptive case

$$
\begin{aligned}
\partial_t n(t,x) &= \big[r(x) - d(x)\rho(t) - \mu(x)\varphi(t)\big]\, n(t,x),\\
\partial_t \ell(t,y) &= p(t,y) - \big(\nu(y)\rho(t) + k_1\big)\,\ell(t,y),\\
\partial_t p(t,y) &= \chi(t,y)\,p(t,y) - k_2\, p(t,y)^2,
\end{aligned}
$$

with tumour mass $\rho(t) = \int_0^1 n(t,x)\,dx$, immune pressure $\varphi(t) = \int_0^1 \psi(y)\ell(t,y)\,dy$, and stimulation $\chi(t,y) = \int_0^1 \omega(x,y) n(t,x)\,dx$. The initial data are $n(0,\cdot) = n^0$, $\ell(0,\cdot) = \ell^0$ and $p(0,\cdot) = p^0$.

- $r$ is the proliferation rate and $d\rho$ is nonlocal competition.
- $\mu$ is susceptibility to immune killing.
- $\psi$ is the weight giving the efficacy of effectors of trait $y$.
- $\omega(x,y)$ is the kernel by which tumour cells of trait $x$ stimulate naïve lymphocytes of trait $y$.
- $\nu$ is immunoediting, that is, exhaustion of effectors by the tumour.
- $k_1, k_2 > 0$ are decay and self-limitation rates.

**A priori bounds.** Set $\bar\rho = \rho^\star = \max_{x \in [0,1]} r(x)/d(x)$ and $\omega^M(y) = \max_{x \in [0,1]} \omega(x,y)$. Also set $\bar p(y) = \omega^M(y)\rho^\star/k_2$, $\bar\ell(y) = \bar p(y)/k_1$ and $\bar\varphi = \int_0^1 \psi(y)\bar\ell(y)\,dy$. These are the bounds on the long-time mass $\limsup_t \rho$ and pressure $\limsup_t \varphi$.

**Hypotheses.** The functions $r, d, \mu, \psi, \nu$ are positive and continuous on $[0,1]$, and $\omega$ is positive and continuous on $[0,1]^2$. The initial data are continuous with $n^0 > 0$ and $p^0 > 0$ on $[0,1]$. For all $0 < \rho \le \bar\rho$ and $0 < \varphi \le \bar\varphi$, the fitness $x \mapsto r(x) - d(x)\rho - \mu(x)\varphi$ has a unique maximizer $x(\rho,\varphi)$.

**Notation.** Weak convergence in the space $\mathcal M([0,1])$ of measures on $[0,1]$ is convergence against continuous functions. Eradication means the limit $n^\infty = 0$. The Dirac limit is the alternative $n^\infty = \rho^\infty\,\delta_{x^\infty}$ of [Malignancy concentration under innate immunity](malignancy-concentration-under-innate-immunity.md), where $\delta_{x^\infty}$ is the Dirac mass at the trait $x^\infty$ and $\rho^\infty$ is the total mass of $n^\infty$.

**Proposition.** Suppose $n(t,\cdot)$ converges weakly in the space of measures on $[0,1]$ to $n^\infty$. If moreover $\min_{x}\big(r(x) - \mu(x)\bar\varphi\big) > 0$, the tumour mass stays bounded away from zero, eradication is impossible and the Dirac limit is the only option.

## Depends on

- [Malignancy concentration under innate immunity](malignancy-concentration-under-innate-immunity.md)

## Proof depends on

- [Malignancy concentration under innate immunity](malignancy-concentration-under-innate-immunity.md)

## Sources

- Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the tumour-immune response*, arXiv:2301.05473 (2023), Section 4.1.2 (a priori bounds, assumption (H)) and Remark 4.2. <https://doi.org/10.48550/arXiv.2301.05473>
