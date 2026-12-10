# Rational ACR and the real radical

This page asks how, for a mass-action system with rational rate constants, absolute concentration robustness (ACR) with a rational value can be tested by ideal membership, using the real radical of the positive-restriction ideal.

Let $G$ be a chemical reaction network with species $X_1,\dots,X_n$ and $r$ reactions. Let $\mathbb Q_{>0}$ be the set of positive rational numbers and $\mathbb Q^r_{>0}$ the set of vectors of $r$ positive rational numbers, and let $(G,\kappa)$ be the mass-action system with rate constants $\kappa\in\mathbb Q^r_{>0}$. Write $x=(x_1,\dots,x_n)$ for the concentration vector. Here $x_i$ is the concentration of species $X_i$, and it is also the $i$-th variable of the polynomial rings below. Write $\dot x=f_\kappa(x)$ for the mass-action ODEs, whose right-hand sides are the polynomials $f_\kappa(x)_1,\dots,f_\kappa(x)_n$. The **steady-state ideal** is $I=I(G,\kappa)=\langle f_\kappa(x)_1,\dots,f_\kappa(x)_n\rangle$. The positive steady-state locus is $V_{>0}(I)=\{x\in\mathbb R^n_{>0}: f_\kappa(x)=0\}$, the set of positive steady states, where $\mathbb R^n_{>0}$ is the set of vectors whose $n$ coordinates are all positive. A polynomial vanishes on a set if it is zero at every point of the set. The system has **absolute concentration robustness (ACR)** in $X_i$ with ACR-value $\alpha$ if $x^*_i=\alpha$ for every positive steady state $x^*$, where $x^*_i$ is the $i$-th coordinate of $x^*$ (Shinar-Feinberg).

**Positive-restriction ideal.** With new variables $z=(z_1,\dots,z_n)$, set

$$J(G,\kappa)=\big\langle f_\kappa(x)_1,\dots,f_\kappa(x)_n,\ x_1z_1^2-1,\dots,x_nz_n^2-1\big\rangle\subseteq\mathbb Q[x,z],$$

where $\mathbb Q[x,z]=\mathbb Q[x_1,\dots,x_n,z_1,\dots,z_n]$, and write $J=J(G,\kappa)$. Its real variety $V_{\mathbb R}(J)$ is the set of points $(x;z)\in\mathbb R^{2n}$ at which every polynomial of $J$ vanishes. The **real radical** of $J$ is $\sqrt[\mathbb R]{J}=\{p\in\mathbb Q[x,z]: p^{2e}+v_1^2+\dots+v_m^2\in J\text{ for some integers }e,m\ge1\text{ and some }v_1,\dots,v_m\in\mathbb Q[x,z]\}$.

**Theorem.** For $\kappa\in\mathbb Q^r_{>0}$ and $\alpha\in\mathbb Q_{>0}$, ACR in $X_i$ with value $\alpha$ $\iff$ $x_i-\alpha$ vanishes on $V_{>0}(I)$ $\iff$ $x_i-\alpha\in\sqrt[\mathbb R]{J(G,\kappa)}$.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)

## Proof depends on

- [Ideal criterion for ACR](ideal-criterion-for-acr.md)
- [2^n-to-1 projection onto positive steady states](2-n-to-1-projection-onto-positive-steady-states.md)

## Expansion

Every positive steady state lifts to $2^n$ real points of $V(J)$ via $z_i=\pm x_i^{-1/2}$, so a polynomial vanishes on $V_{>0}(I)$ iff it vanishes on $V_{\mathbb R}(J)$. The Real Nullstellensatz identifies the latter vanishing ideal with the real radical $\sqrt[\mathbb R]J$, which is why rationality of $\alpha$ is needed. An irrational ACR value such as $\sqrt{\kappa_1/\kappa_2}$, for rate constants $\kappa_1,\kappa_2$, shows up as its minimal polynomial instead.

## Sources

- L. D. García Puente, E. Gross, H. A. Harrington, M. Johnston, "Absolute concentration robustness: algebra and geometry", *Journal of Symbolic Computation* 128 (2025), 102398, Proposition 3.22, <https://doi.org/10.1016/j.jsc.2024.102398> (preprint arXiv:2401.00078).
