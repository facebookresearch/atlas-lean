# Embedding, Duhamel, and transference estimates in $X^{s,b}$ spaces

For $b > 1/2$, Bourgain spaces embed continuously into $C_t H^s$, control time-localized homogeneous and Duhamel evolutions with a full modulation derivative gain, and inherit all linear Strichartz estimates by transference.

Let $M \in \{\mathbb{R}^d, \mathbb{T}^d\}$, let $h : \widehat{M} \to \mathbb{R}$ be a real dispersion relation with unitary group $S(t) = e^{2\pi i t h(D)}$, let $s \in \mathbb{R}$, and fix a smooth cutoff $\eta \in C_c^\infty(\mathbb{R})$.

1. **Continuous embedding:** If $b > 1/2$, then $X^{s,b}$ embeds continuously into $C^0_t(\mathbb{R}; H^s(M))$, with

$$\sup_{t \in \mathbb{R}} \|u(t)\|_{H^s(M)} \le C_b \|u\|_{X^{s,b}}.$$

2. **Homogeneous linear estimate:** If $h$ is a polynomial, then for every $b \in \mathbb{R}$ and $u_0 \in H^s(M)$,

$$\|\eta(t) S(t) u_0\|_{X^{s,b}} \le C_{\eta, b} \|u_0\|_{H^s(M)}.$$

3. **Inhomogeneous Duhamel estimate:** If $h$ is a polynomial and $1/2 < b \le 1$, then for every $F \in X^{s, b-1}(\mathbb{R} \times M)$,

$$\left\| \eta(t) \int_0^t S(t - t') F(t')\,dt' \right\|_{X^{s,b}} \le C_{\eta, b} \|F\|_{X^{s, b-1}}.$$

4. **Transference principle:** If $Y$ is a translation-invariant Banach space of spacetime functions satisfying $\|e^{2\pi i t \tau_0} S(t) u_0\|_Y \le C_0 \|u_0\|_{H^s(M)}$ uniformly in $\tau_0 \in \mathbb{R}$, then for every $b > 1/2$ and $u \in X^{s,b}(\mathbb{R} \times M)$,

$$\|u\|_Y \le C_{0, b} \|u\|_{X^{s,b}}.$$

## Depends on

- [Bourgain Fourier restriction norm space $X^{s,b}$](bourgain-xsb-space.md)

## Proof depends on

- [Bourgain Fourier restriction norm space $X^{s,b}$](bourgain-xsb-space.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, AMS CBMS 106 (2006), §2.6, Lemmas 2.8, 2.9, 2.10, and Proposition 2.12, [DOI: 10.1090/cbms/106](https://doi.org/10.1090/cbms/106).
- J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets and applications to nonlinear evolution equations, Part I: Schrödinger equations*, Geom. Funct. Anal. 3(2) (1993), 107–156, [DOI: 10.1007/bf01896020](https://doi.org/10.1007/bf01896020).
