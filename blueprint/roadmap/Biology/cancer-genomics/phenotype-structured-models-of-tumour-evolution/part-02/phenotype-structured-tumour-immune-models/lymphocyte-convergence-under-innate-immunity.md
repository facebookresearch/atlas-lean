# Lymphocyte convergence under innate immunity

This page concerns the long-time behaviour of the lymphocyte populations in a phenotype-structured tumour-immune model without treatment, in the innate, non-adaptive case. The question is what happens to the effector and naïve lymphocyte densities when the tumour density converges.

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

**Hypotheses.** The functions $r, d, \mu, \psi, \nu$ are positive and continuous on $[0,1]$, and $\omega$ is positive and continuous on $[0,1]^2$. The initial data are continuous with $n^0 > 0$ and $p^0 > 0$ on $[0,1]$. No unique-maximizer assumption on the fitness is needed.

**Notation.** Weak convergence in the space $\mathcal M([0,1])$ of measures on $[0,1]$ is convergence against continuous functions. For a limit measure $n^\infty$, $\rho^\infty = \int_0^1 dn^\infty(x)$ is its total mass.

**Lemma.** Suppose $n(t,\cdot)$ converges weakly in the space of measures on $[0,1]$ to $n^\infty$, with total mass $\rho^\infty$. The lymphocyte densities then converge pointwise to $p^\infty(y) = \frac{1}{k_2}\int_0^1 \omega(x,y)\,dn^\infty(x)$ and $\ell^\infty(y) = p^\infty(y)/(\nu(y)\rho^\infty + k_1)$.

## Expansion

The equations for $p$ and $\ell$ are logistic and linear in their own variables. The weak convergence of $n$ then turns into convergence of $\ell$ and $p$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the tumour-immune response*, arXiv:2301.05473 (2023), Section 4.1, Lemma 1. <https://doi.org/10.48550/arXiv.2301.05473>
