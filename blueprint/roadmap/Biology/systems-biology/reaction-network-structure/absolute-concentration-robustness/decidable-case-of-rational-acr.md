# Decidable case of rational ACR

This page asks when absolute concentration robustness (ACR) of a mass-action system with rational rate constants can be decided by a Gröbner-basis membership test, using a decomposition of its positive-restriction ideal into parts with and without real zeros.

Let $G$ be a chemical reaction network with species $X_1,\dots,X_n$ and $r$ reactions. Let $\mathbb Q_{>0}$ be the set of positive rational numbers and $\mathbb Q^r_{>0}$ the set of vectors of $r$ positive rational numbers, and let $(G,\kappa)$ be the mass-action system with rate constants $\kappa\in\mathbb Q^r_{>0}$. Write $x=(x_1,\dots,x_n)$ for the concentration vector. For $j\in\{1,\dots,n\}$, $x_j$ is the concentration of species $X_j$, and it is also the $j$-th $x$-variable of the polynomial rings below. Write $\dot x=f_\kappa(x)$ for the mass-action ODEs, whose right-hand sides are the polynomials $f_\kappa(x)_1,\dots,f_\kappa(x)_n$. A positive steady state is a point $x^*\in\mathbb R^n_{>0}$ with $f_\kappa(x^*)=0$, where $\mathbb R^n_{>0}$ is the set of vectors whose $n$ coordinates are all positive. The system has **absolute concentration robustness (ACR)** in $X_j$ with ACR-value $\alpha$ if $x^*_j=\alpha$ for every positive steady state $x^*$, where $x^*_j$ is the $j$-th coordinate of $x^*$ (Shinar-Feinberg).

**Positive-restriction ideal.** With new variables $z=(z_1,\dots,z_n)$, set

$$J=J(G,\kappa)=\big\langle f_\kappa(x)_1,\dots,f_\kappa(x)_n,\ x_1z_1^2-1,\dots,x_nz_n^2-1\big\rangle\subseteq\mathbb Q[x,z],$$

where $\mathbb Q[x,z]=\mathbb Q[x_1,\dots,x_n,z_1,\dots,z_n]$. Let $\mathbb R[x,z]=\mathbb R[x_1,\dots,x_n,z_1,\dots,z_n]$. For an ideal $K$ of $\mathbb Q[x,z]$, $V_{\mathbb R}(K)$ is the set of points of $\mathbb R^{2n}$ at which every polynomial of $K$ vanishes, and $\varnothing$ is the empty set. Below, $Q_1,Q_2$ and $P_1,\dots,P_\ell$ are ideals of $\mathbb Q[x,z]$, for a positive integer $\ell$. $P_i$ remains prime over $\mathbb R$ if the ideal $\widetilde P_i$ that $P_i$ generates in $\mathbb R[x,z]$ is prime. A non-singular real zero of $P_i$ is a point of $V_{\mathbb R}(P_i)$ at which the Jacobian matrix of a finite generating set of $P_i$ has rank $2n-d_i$, where $d_i$ is the Krull dimension of $\mathbb R[x,z]/\widetilde P_i$.

**Theorem.** Let $\kappa\in\mathbb Q^r_{>0}$ and $\alpha\in\mathbb Q_{>0}$. Suppose $J=Q_1\cap Q_2$ with $V_{\mathbb R}(Q_2)=\varnothing$ and $Q_1=P_1\cap\dots\cap P_\ell$ with each $V_{\mathbb R}(P_i)\ne\varnothing$, and suppose each $P_i$ remains prime over $\mathbb R$ and has a non-singular real zero. Then $(G,\kappa)$ has ACR in $X_j$ with value $\alpha$ iff $x_j-\alpha\in Q_1$, a test performed by Gröbner bases.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)

## Proof depends on

- [Rational ACR and the real radical](rational-acr-and-the-real-radical.md)

## Expansion

Real radicals are hard to compute in general, but a prime ideal with a non-singular real zero is real (equals its real radical), which gives the decidable case after discarding components with no real points.

## Sources

- L. D. García Puente, E. Gross, H. A. Harrington, M. Johnston, "Absolute concentration robustness: algebra and geometry", *Journal of Symbolic Computation* 128 (2025), 102398, Theorem 3.28, <https://doi.org/10.1016/j.jsc.2024.102398> (preprint arXiv:2401.00078).
