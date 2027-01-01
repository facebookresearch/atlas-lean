# Fock-space bound for weighted Bargmann Wronskians

Let $B$ be the Bargmann transform and let $C$ be any subset of $L^2(\mathbb R;\mathbb C)$. Consider the class of entire functions

$$
\mathcal A(C)=\{Bf:f\in C\}\;\cup\;\{FH(F'H-H'F):F=Bf,\ H=Bh,\ f,h\in C\},
$$

where primes denote complex differentiation. Then $\mathcal A(C)\subseteq\mathcal F_{4\pi}^2(\mathbb C)$: each member $U$ of this class satisfies $\int_{\mathbb C}|U(z)|^2e^{-4\pi|z|^2}\,dA(z)<\infty$, with $dA$ denoting planar Lebesgue area.

## Expansion

The proof uses the first-Hermite identity in equation (4). For $u\in L^2(\mathbb R;\mathbb C)$, set $h_1(t)=2^{5/4}\pi t e^{-\pi t^2}$ and, for $z=x+iy$ with $x,y\in\mathbb R$, set $\eta(z)=\exp(-\pi ixy+\pi|z|^2/2)$. The identity is

$$
\eta(z)V_{h_1}u(x,-y)=(Bu)'(z)-\pi\overline z\,(Bu)(z).
$$

In $F'H-H'F$, the two terms containing $\pi\overline z\,FH$ cancel, and the difference of the remaining terms is entire, although each term alone need not be holomorphic. To bound each term in the weighted $L^2$ space of weight $2\pi$, use the pointwise estimate of equation (2): for an entire $U$ with finite normalized Fock norm $\|U\|_\gamma^2=(\gamma/\pi)\int_{\mathbb C}|U(z)|^2e^{-\gamma|z|^2}\,dA(z)$, where $\gamma>0$, the bound is $|U(z)|e^{-\gamma|z|^2/2}\leq\|U\|_\gamma$. Apply it at weight $\pi$ to $F$ and $H$, and use the STFT norm identity $\|V_{h_1}u\|_{L^2(\mathbb R^2)}=\|u\|_{L^2(\mathbb R)}\|h_1\|_{L^2(\mathbb R)}$ for the other factors. The Fock product lemma then adds the two weights $\pi$ to reach $4\pi$.

## Depends on

- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)

## Proof depends on

- [Products add Bargmann–Fock weight parameters](fock-product-adds-weights.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)

## Sources

- P. Grohs, L. Liehr, and M. Rathmair, Multi-window STFT phase retrieval: Lattice uniqueness, J. Funct. Anal. 288 (2025), 110733, doi:10.1016/j.jfa.2024.110733, arXiv:2207.10620v3, Section 4.1, Proposition 4.1 and Lemma 4.2, pp. 11 and 13; Section 2.1, equations (2) and (4), pp. 6–7; Section 1.2, STFT norm identity, p. 6 of the arXiv version.
