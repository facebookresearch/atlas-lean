# Malignancy concentration under innate immunity

This page concerns the long-time behaviour of a phenotype-structured tumour-immune model without treatment. It treats the innate, non-adaptive case, where the immune pressure on tumour cells does not depend on their malignancy trait. The question is what the limit of the tumour density can be when that density converges.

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

**Hypotheses.** The functions $r, d, \mu, \psi, \nu$ are positive and continuous on $[0,1]$, and $\omega$ is positive and continuous on $[0,1]^2$. The initial data are continuous with $n^0 > 0$ and $p^0 > 0$ on $[0,1]$. For all $0 < \rho \le \bar\rho$ and $0 < \varphi \le \bar\varphi$, the fitness $x \mapsto r(x) - d(x)\rho - \mu(x)\varphi$ has a unique maximizer $x(\rho,\varphi)$; strict concavity of this function suffices.

**Notation.** $\delta_{x}$ is the Dirac mass at $x$. Weak convergence in the space $\mathcal M([0,1])$ of measures on $[0,1]$ is convergence against continuous functions. For a limit measure $n^\infty$, $\rho^\infty = \int_0^1 dn^\infty(x)$ is its total mass. The limit pressure is $\varphi^\infty = \lim_t \varphi(t) = \int_0^1 \psi(y)\ell^\infty(y)\,dy$. This limit exists because $\ell(t,\cdot)$ converges pointwise to $\ell^\infty$ by [Lymphocyte convergence under innate immunity](lymphocyte-convergence-under-innate-immunity.md), together with dominated convergence.

**Theorem.** Suppose $n(t,\cdot)$ converges weakly in the space of measures on $[0,1]$ to $n^\infty$. Then either $n^\infty = 0$ (eradication) or

$$
n^\infty = \rho^\infty\, \delta_{x^\infty}, \qquad x^\infty = x(\rho^\infty, \varphi^\infty),
$$

where $(\rho^\infty, \varphi^\infty)$ solves

$$
\rho = \max_{x \in [0,1]} \frac{r(x) - \mu(x)\varphi}{d(x)}, \qquad \varphi = \frac{\rho}{k_2}\int_0^1 \frac{\psi(y)\,\omega(x(\rho,\varphi), y)}{\nu(y)\rho + k_1}\,dy.
$$

## Expansion

The equations for $p$ and $\ell$ are logistic and linear in their own variables. This gives $\limsup_t p \le \omega^M(y)\rho^\star/k_2$, $\limsup_t \ell \le \bar p/k_1$ and hence $\limsup_t \varphi \le \bar\varphi$. Dominated convergence then turns the weak convergence of $n$ into convergence of $\varphi$, $\ell$ and $p$.

For each fixed $x$, $n(t,x)$ solves $z' = a(t)z$ with $a(t) \to r(x) - d(x)\rho^\infty - \mu(x)\varphi^\infty$. Suppose this limit fitness were positive at some $x_0$. Positivity of $n^0$ on an interval around $x_0$ would then make $\rho$ grow exponentially, which contradicts convergence. If instead it were negative everywhere, $\rho \to 0$.

So the limit fitness has maximum exactly $0$, which is the equation for $\rho^\infty$. The limit measure must sit on the zero set, and the unique-maximizer hypothesis reduces that set to the single trait $x^\infty$. This is the standard selection mechanism of phenotype-structured models without mutation: the population concentrates on the fittest trait in the environment it creates.

## Depends on

- [Lymphocyte convergence under innate immunity](lymphocyte-convergence-under-innate-immunity.md)

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Lymphocyte convergence under innate immunity](lymphocyte-convergence-under-innate-immunity.md)

## Sources

- Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the tumour-immune response*, arXiv:2301.05473 (2023), Section 4.1, Theorem 4.1. <https://doi.org/10.48550/arXiv.2301.05473>
