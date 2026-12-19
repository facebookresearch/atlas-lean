# Single-contraction criterion for uniform property Gamma

**Lemma (Castillejos–Evington–Tikuisis–White, Remark 2.4).** Let $A$ be a separable $C^*$-algebra with nonempty weak-* compact tracial state space $T(A)$. Write $\|x\|_{2,T(A)}=\sup_{\tau\in T(A)}\tau(x^*x)^{1/2}$ for the uniform tracial seminorm. Then $A$ has uniform property $\Gamma$ if and only if there is a fixed $\lambda\in(0,1)$ with the following property: for each finite $F\subseteq A$ and each $\varepsilon>0$, there is a positive contraction $e\in A$ with $\|e^2-e\|_{2,T(A)}<\varepsilon$ and

$$
\|ea-ae\|<\varepsilon,\qquad
\sup_{\tau\in T(A)}|\tau(ae)-\lambda\tau(a)|<\varepsilon
\qquad(a\in F),
$$

where $\|\cdot\|$ is the $C^*$-norm.

In the ultrapower formulation, fix a free ultrafilter $\omega$ on $\mathbb N$ and form the quotient $A^\omega$ of bounded sequences in $A$ by those whose uniform tracial seminorm tends to zero along $\omega$. Each sequence $(\tau_j)$ in $T(A)$ defines a limit trace $\rho$ on this quotient by $\rho([(x_j)])=\lim_{j\to\omega}\tau_j(x_j)$. Uniform property $\Gamma$ requires, for every integer $n\geq 1$, projections $p_1,\ldots,p_n$ in $A^\omega$ commuting with the constant-sequence image of $A$ and summing to the unit of $A^\omega$, such that $\rho(ap_i)=\rho(a)/n$ for each $a\in A$, each limit trace $\rho$, and each $i$.

## Depends on

- [Uniform tracial quotient and all-order trace splitting](uniform-tracial-quotient-and-trace-splitting.md).

## Sources

- J. Castillejos, S. Evington, A. Tikuisis and S. White, *Uniform property Gamma*, Int. Math. Res. Not. IMRN 2022, no. 13, 9864–9908, <https://doi.org/10.1093/imrn/rnaa282>; [arXiv:1912.04207v3](https://arxiv.org/abs/1912.04207v3), Section 2, Remark 2.4, equation (2.11), for the criterion; Section 1, equations (1.1), (1.4), (1.5) and Proposition 1.1, and Section 2, Definition 2.1, for the ultrapower formulation.
