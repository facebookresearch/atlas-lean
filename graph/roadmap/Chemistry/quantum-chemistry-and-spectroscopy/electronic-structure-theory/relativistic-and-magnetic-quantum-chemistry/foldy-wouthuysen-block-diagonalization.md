# Foldy-Wouthuysen Block Diagonalization

The free Dirac operator is unitarily equivalent, by an explicit Fourier multiplier, to $\beta\sqrt{c^2p^2+m^2c^4}$, which acts separately on upper and lower spinor components; the same construction block-diagonalizes every Dirac operator of the form supercharge plus mass.

**Free case.** Let $m>0$, $c>0$, $\hbar=1$, $p=-i\nabla$, and $H_0=c\,\boldsymbol{\alpha}\cdot p+\beta mc^2$ on $L^2(\mathbb{R}^3;\mathbb{C}^4)$ with domain $H^1$. Write $E(p)=\sqrt{c^2p^2+m^2c^4}$ and define, as Fourier multipliers,

$$
U_{\mathrm{FW}}=\frac{E(p)+mc^2+\beta c\,\boldsymbol{\alpha}\cdot p}{\sqrt{2E(p)\,(E(p)+mc^2)}} .
$$

**Theorem (free).** $U_{\mathrm{FW}}$ is unitary on $L^2(\mathbb{R}^3;\mathbb{C}^4)$, maps $H^1$ onto $H^1$, and

$$
U_{\mathrm{FW}}H_0U_{\mathrm{FW}}^{*}=\beta E(p)=\begin{pmatrix}E(p)\mathbf{1}_2&0\\0&-E(p)\mathbf{1}_2\end{pmatrix}.
$$

**Abstract case.** Let $\tau$ be a self-adjoint unitary on a Hilbert space $\mathcal{H}$, let $Q$ be self-adjoint with $\tau D(Q)=D(Q)$ and $\tau Q=-Q\tau$ on $D(Q)$, and let $m>0$. Put $H=Q+m\tau$ on $D(Q)$, $|H|=(H^2)^{1/2}$ and $\operatorname{sgn}H=H|H|^{-1}$.

**Theorem (abstract).** The operator

$$
U=\big(1+\tau\operatorname{sgn}H\big)\big(2+2m|H|^{-1}\big)^{-1/2}
$$

is unitary, maps $D(H)$ onto itself, and $UHU^{*}=\tau|H|=\tau\sqrt{Q^2+m^2}$, an operator commuting with $\tau$, hence block diagonal with respect to $\mathcal{H}=\ker(\tau-1)\oplus\ker(\tau+1)$.

## Context

Separating electronic from positronic degrees of freedom is the starting point of every two-component relativistic method in quantum chemistry. The explicit free transformation and its abstract version for supersymmetric Dirac operators are the exact references against which approximate decouplings are measured.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $Q^2$ commutes with $\tau$, so do $H^2=Q^2+m^2$ and $|H|$, and the anticommutator satisfies $\tau\operatorname{sgn}H+\operatorname{sgn}H\,\tau=2m|H|^{-1}$. With $K=1+\tau\operatorname{sgn}H$ one computes $KK^{*}=K^{*}K=2+2m|H|^{-1}$, a positive operator commuting with $K$, so $U=K(K^{*}K)^{-1/2}$ is unitary, and a direct calculation gives $KHK^{*}=2\tau(1+m|H|^{-1})|H|$, hence $UHU^{*}=\tau|H|$. The free case is the specialization $\tau=\beta$, $Q=c\boldsymbol{\alpha}\cdot p$, $m\mapsto mc^2$, where $\operatorname{sgn}H_0=H_0/E(p)$ reproduces the displayed multiplier. Prerequisites are the Borel functional calculus for unbounded self-adjoint operators (sign and absolute value), commutation of functions of $H^2$ with operators commuting with $H^2$, and Fourier-multiplier calculus on $H^1$.

## Sources

- [L. L. Foldy and S. A. Wouthuysen, On the Dirac theory of spin 1/2 particles and its non-relativistic limit, Phys. Rev. 78 (1950) 29-36](https://doi.org/10.1103/PhysRev.78.29)
- [B. Thaller, The Dirac Equation, Springer (1992), Sec. 5.6](https://doi.org/10.1007/978-3-662-02753-0)
