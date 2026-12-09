# Malignancy concentration under adaptive immunity

This page concerns the long-time behaviour of a phenotype-structured tumour-immune model without treatment. It treats the adaptive case, where the immune pressure on a tumour cell depends on its malignancy trait through a kernel. The question is what the limit of the tumour density can be when that density converges.

**Model.** Tumour cells $n(t,x)$ carry a malignancy trait $x \in [0,1]$. Effector lymphocytes (activated NK and competent T cells) $\ell(t,y)$ and naïve or inactive lymphocytes $p(t,y)$ carry an anti-tumour aggressiveness trait $y \in [0,1]$. Without treatment (or with a constant checkpoint-inhibitor dose absorbed into $\nu$), in the adaptive case

$$
\begin{aligned}
\partial_t n(t,x) &= \big[r(x) - d(x)\rho(t) - \mu(x)\varphi(t,x)\big]\, n(t,x),\\
\partial_t \ell(t,y) &= p(t,y) - \big(\nu(y)\rho(t) + k_1\big)\,\ell(t,y),\\
\partial_t p(t,y) &= \chi(t,y)\,p(t,y) - k_2\, p(t,y)^2,
\end{aligned}
$$

with tumour mass $\rho(t) = \int_0^1 n(t,x)\,dx$, trait-specific immune pressure $\varphi(t,x) = \int_0^1 \Psi(x,y)\ell(t,y)\,dy$, and stimulation $\chi(t,y) = \int_0^1 \omega(x,y) n(t,x)\,dx$. The initial data are $n(0,\cdot) = n^0$, $\ell(0,\cdot) = \ell^0$ and $p(0,\cdot) = p^0$.

- $r$ is the proliferation rate and $d\rho$ is nonlocal competition.
- $\mu$ is susceptibility to immune killing.
- $\Psi(x,y)$ is the kernel weighting the action of effectors of trait $y$ on tumour cells of trait $x$.
- $\omega(x,y)$ is the kernel by which tumour cells of trait $x$ stimulate naïve lymphocytes of trait $y$.
- $\nu$ is immunoediting, that is, exhaustion of effectors by the tumour.
- $k_1, k_2 > 0$ are decay and self-limitation rates.

**A priori bounds.** Set $\bar\rho = \rho^\star = \max_{x \in [0,1]} r(x)/d(x)$ and $\omega^M(y) = \max_{x \in [0,1]} \omega(x,y)$. Also set $\bar\ell(y) = \omega^M(y)\rho^\star/(k_1 k_2)$. These are the bounds on the long-time mass $\limsup_t \rho$ and on the effector density $\limsup_t \ell(t,y)$.

**Hypotheses.** The functions $r, d, \mu, \nu$ are positive and continuous on $[0,1]$. The kernels $\Psi$ and $\omega$ are positive and continuous on $[0,1]^2$, so $\Psi \in C([0,1]^2)$. The initial data are continuous with $n^0 > 0$ and $p^0 > 0$ on $[0,1]$. For all $0 < \rho \le \bar\rho$ and all $\ell \in C([0,1])$ with $0 \le \ell(y) \le \bar\ell(y)$ on $[0,1]$, the fitness $x \mapsto r(x) - d(x)\rho - \mu(x)\int_0^1 \Psi(x,y)\ell(y)\,dy$ has a unique maximizer $x(\rho,\ell)$.

**Notation.** $\delta_{x}$ is the Dirac mass at $x$. Weak convergence in the space $\mathcal M([0,1])$ of measures on $[0,1]$ is convergence against continuous functions. For a limit measure $n^\infty$, $\rho^\infty = \int_0^1 dn^\infty(x)$ is its total mass and $\ell^\infty = \lim_t \ell(t,\cdot)$ is the limit effector density.

**Theorem.** In the adaptive case, where the pressure is trait-specific, $\varphi(t,x) = \int_0^1 \Psi(x,y)\ell(t,y)\,dy$, the same dichotomy holds as in the innate case. Suppose $n(t,\cdot)$ converges weakly in the space of measures on $[0,1]$ to $n^\infty$. Then either $n^\infty = 0$ (eradication) or $n^\infty = \rho^\infty\,\delta_{x^\infty}$. Here $x^\infty = x(\rho^\infty, \ell^\infty)$ is the unique maximizer of $r(x) - d(x)\rho - \mu(x)\int_0^1 \Psi(x,y)\ell(y)\,dy$ at $(\rho,\ell) = (\rho^\infty,\ell^\infty)$. The pair $(\rho^\infty,\ell^\infty)$ solves the following fixed-point system in $(\rho, \ell) \in \mathbb{R} \times C([0,1])$:

$$
\rho = \max_{x \in [0,1]} \frac{r(x) - \mu(x)\int_0^1 \Psi(x,y)\ell(y)\,dy}{d(x)}, \qquad \ell(y) = \frac{\rho}{k_2}\,\frac{\omega(x(\rho,\ell), y)}{\nu(y)\rho + k_1}, \quad y \in [0,1].
$$

## Expansion

This is the standard selection mechanism of phenotype-structured models without mutation: the population concentrates on the fittest trait in the environment it creates.

## Depends on

None.

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Malignancy concentration under innate immunity](malignancy-concentration-under-innate-immunity.md)

## Sources

- Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the tumour-immune response*, arXiv:2301.05473 (2023), Section 4.1.4, Theorem 4.2. <https://doi.org/10.48550/arXiv.2301.05473>
