# Real-component criterion for ACR

This page asks how absolute concentration robustness (ACR) of a mass-action system in one species can be read off from geometry, namely from the real connected components of the real zero set of the ideal of the positive steady-state locus.

Let $G$ be a chemical reaction network with species $X_1,\dots,X_n$, and let $(G,\kappa)$ be the mass-action system with positive rate constants $\kappa$. Write $x=(x_1,\dots,x_n)$ for the concentration vector. Here $x_i$ is the concentration of species $X_i$, and it is also the $i$-th variable of the polynomial ring $\mathbb R[x]=\mathbb R[x_1,\dots,x_n]$ and the $i$-th coordinate of $\mathbb R^n$. Write $\dot x=f_\kappa(x)$ for the mass-action ODEs, whose right-hand sides are the polynomials $f_\kappa(x)_1,\dots,f_\kappa(x)_n$. The **steady-state ideal** is $I=I(G,\kappa)=\langle f_\kappa(x)_1,\dots,f_\kappa(x)_n\rangle\subseteq\mathbb R[x]$. The positive steady-state locus is $V_{>0}(I)=\{x\in\mathbb R^n_{>0}: f_\kappa(x)=0\}$, the set of positive steady states, where $\mathbb R^n_{>0}$ is the set of vectors whose $n$ coordinates are all positive. The system has **absolute concentration robustness (ACR)** in $X_i$ with ACR-value $\alpha>0$ if $x^*_i=\alpha$ for every positive steady state $x^*$, where $x^*_i$ is the $i$-th coordinate of $x^*$ (Shinar-Feinberg).

For an ideal $K\subseteq\mathbb R[x]$, $V_{\mathbb R}(K)$ is the real variety of $K$: the set of points of $\mathbb R^n$ at which every polynomial of $K$ vanishes. The **positive part** is the ideal of all $h\in\mathbb R[x]$ with $h(x)=0$ for every $x\in V_{>0}(I)$, so $V_{\mathbb R}$ of the positive part is its real variety. A real connected component of a real variety is a connected component of it in the Euclidean topology of $\mathbb R^n$. For $\alpha>0$, $\{x_i=\alpha\}$ is the hyperplane of points of $\mathbb R^n$ whose $i$-th coordinate equals $\alpha$.

**Theorem.** $(G,\kappa)$ has ACR in $X_i$ iff, for some $\alpha>0$, $V_{\mathbb R}$ of the positive part lies in the hyperplane $\{x_i=\alpha\}$, iff every real connected component of that real variety does.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)

## Proof depends on

- [Ideal criterion for ACR](ideal-criterion-for-acr.md)

## Sources

- L. D. García Puente, E. Gross, H. A. Harrington, M. Johnston, "Absolute concentration robustness: algebra and geometry", *Journal of Symbolic Computation* 128 (2025), 102398, Corollary 5.3, <https://doi.org/10.1016/j.jsc.2024.102398> (preprint arXiv:2401.00078).
