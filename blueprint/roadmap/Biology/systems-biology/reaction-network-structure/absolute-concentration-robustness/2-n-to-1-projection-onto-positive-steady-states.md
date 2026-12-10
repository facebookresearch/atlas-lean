# 2^n-to-1 projection onto positive steady states

This page concerns the positive-restriction ideal of a mass-action system with rational rate constants. It asks how the real zeros of this ideal, which has extra variables, relate to the positive steady states of the system.

Let $G$ be a chemical reaction network with species $X_1,\dots,X_n$ and $r$ reactions, and let $(G,\kappa)$ be the mass-action system with rate constants $\kappa\in\mathbb Q^r_{>0}$, where $\mathbb Q^r_{>0}$ is the set of vectors of $r$ positive rational numbers. Write $x=(x_1,\dots,x_n)$ for the concentration vector, where $x_i$ is the concentration of species $X_i$, and write $\dot x=f_\kappa(x)$ for the mass-action ODEs, whose right-hand sides are the polynomials $f_\kappa(x)_1,\dots,f_\kappa(x)_n$. The **steady-state ideal** is $I=I(G,\kappa)=\langle f_\kappa(x)_1,\dots,f_\kappa(x)_n\rangle$. The positive steady-state locus is $V_{>0}(I)=\{x\in\mathbb R^n_{>0}: f_\kappa(x)=0\}$, where $\mathbb R^n_{>0}$ is the set of vectors whose $n$ coordinates are all positive.

**Positive-restriction ideal.** With new variables $z=(z_1,\dots,z_n)$, set

$$J=J(G,\kappa)=\big\langle f_\kappa(x)_1,\dots,f_\kappa(x)_n,\ x_1z_1^2-1,\dots,x_nz_n^2-1\big\rangle\subseteq\mathbb Q[x,z],$$

where $\mathbb Q[x,z]=\mathbb Q[x_1,\dots,x_n,z_1,\dots,z_n]$. Its real variety $V_{\mathbb R}(J)$ is the set of points $(x;z)\in\mathbb R^{2n}$ at which every polynomial of $J$ vanishes. A map is $2^n$-to-1 if every point of its image has exactly $2^n$ preimages.

**Lemma.** The projection $(x;z)\mapsto x$ is a $2^n$-to-1 surjection $V_{\mathbb R}(J)\to V_{>0}(I)$ (a real Rabinowitsch trick).

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)

## Proof depends on

None.

## Expansion

Every positive steady state lifts to $2^n$ real points of $V(J)$ via $z_i=\pm x_i^{-1/2}$.

## Sources

- L. D. García Puente, E. Gross, H. A. Harrington, M. Johnston, "Absolute concentration robustness: algebra and geometry", *Journal of Symbolic Computation* 128 (2025), 102398, Lemma 3.20, <https://doi.org/10.1016/j.jsc.2024.102398> (preprint arXiv:2401.00078).
