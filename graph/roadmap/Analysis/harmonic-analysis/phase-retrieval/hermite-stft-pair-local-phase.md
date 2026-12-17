# Pointwise phase recovery for two Hermite STFT coefficients

Use the STFT convention that is conjugate-linear in the window. Set $h_0(t)=2^{1/4}e^{-\pi t^2}$ and $h_1(t)=2^{5/4}\pi t e^{-\pi t^2}$, and write $g_p=\lambda h_0+\mu h_1$ for $p=(\lambda,\mu)\in\mathbb C^2$. Let $P\subseteq\mathbb C^2$ do phase retrieval: for the Hermitian inner product $\langle u,p\rangle=u_1\overline{p_1}+u_2\overline{p_2}$, equality of $|\langle u,p\rangle|$ and $|\langle v,p\rangle|$ for every $p\in P$ implies $u=\xi v$ for some $|\xi|=1$. Fix $z\in\mathbb R^2$ and $f,h\in L^2(\mathbb R;\mathbb C)$. If $|V_{g_p}f(z)|=|V_{g_p}h(z)|$ for every $p\in P$, then there is a scalar $\tau_z\in\mathbb C$ with $|\tau_z|=1$ such that

$$
\bigl(V_{h_0}f(z),V_{h_1}f(z)\bigr)=\tau_z\bigl(V_{h_0}h(z),V_{h_1}h(z)\bigr).
$$

The same scalar relates both coefficients at the fixed point $z$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)

## Proof depends on

None.

## Sources

- P. Grohs, L. Liehr, and M. Rathmair, Multi-window STFT phase retrieval: Lattice uniqueness, J. Funct. Anal. 288 (2025), 110733, doi:10.1016/j.jfa.2024.110733, arXiv:2207.10620v3, Section 1.1 (window formulas) and Section 4.1, proof of Proposition 4.1, step (a), equation (9), p. 12 of the arXiv version.
