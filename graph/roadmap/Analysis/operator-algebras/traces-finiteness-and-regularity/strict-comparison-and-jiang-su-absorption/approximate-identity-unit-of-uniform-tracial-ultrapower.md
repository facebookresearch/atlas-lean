# Approximate identities give the unit of the uniform tracial ultrapower

**Lemma (Castillejos–Evington–Tikuisis–White, Proposition 1.1).** Let $A$ be a separable $C^*$-algebra, possibly nonunital, whose tracial state space $T(A)$ is nonempty and weak-* compact. Fix a free ultrafilter $\omega$ on $\mathbb N$. For $a\in A$ set $\|a\|_{2,T(A)}=\sup_{\tau\in T(A)}\tau(a^*a)^{1/2}$, and let $A^\omega$ be the quotient of the operator-norm bounded sequences in $A$ by the sequences $(a_n)$ with $\lim_{n\to\omega}\|a_n\|_{2,T(A)}=0$. Write $\iota(a)$ for the class of the constant sequence with value $a$. Write $T_\omega(A)$ for the limit traces on $A^\omega$: a sequence $(\tau_n)$ in $T(A)$ gives the trace $[(a_n)]\mapsto\lim_{n\to\omega}\tau_n(a_n)$.

If $(e_n)$ is a two-sided approximate identity of positive contractions in $A$, the class $[(e_n)]$ is the unit of $A^\omega$. The constant images of the same approximate identity also converge to that unit in the uniform two-seminorm of the limit traces:

$$
\lim_{m\to\infty}\sup_{\rho\in T_\omega(A)}\rho\big((1_{A^\omega}-\iota(e_m))^*(1_{A^\omega}-\iota(e_m))\big)^{1/2}=0.
$$

## Sources

- J. Castillejos, S. Evington, A. Tikuisis and S. White, *Uniform property Gamma*, Int. Math. Res. Not. IMRN 2022, no. 13, 9864–9908, <https://doi.org/10.1093/imrn/rnaa282>; [arXiv:1912.04207v3](https://arxiv.org/pdf/1912.04207v3), §1, pp. 5–6, equations (1.1), (1.4)–(1.5) and Proposition 1.1.
