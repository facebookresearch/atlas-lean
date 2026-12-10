# Ideal criterion for ACR

This page asks how absolute concentration robustness (ACR) of a mass-action system in one species can be read off from the ideal of all polynomials that vanish at every positive steady state of the system.

Let $G$ be a chemical reaction network with species $X_1,\dots,X_n$, and let $(G,\kappa)$ be the mass-action system with positive rate constants $\kappa$. Write $x=(x_1,\dots,x_n)$ for the concentration vector. Here $x_i$ is the concentration of species $X_i$, and it is also the $i$-th variable of the polynomial ring $\mathbb R[x]=\mathbb R[x_1,\dots,x_n]$. Write $\dot x=f_\kappa(x)$ for the mass-action ODEs, whose right-hand sides are the polynomials $f_\kappa(x)_1,\dots,f_\kappa(x)_n$. The **steady-state ideal** is $I=I(G,\kappa)=\langle f_\kappa(x)_1,\dots,f_\kappa(x)_n\rangle\subseteq\mathbb R[x]$. The positive steady-state locus is $V_{>0}(I)=\{x\in\mathbb R^n_{>0}: f_\kappa(x)=0\}$, the set of positive steady states, where $\mathbb R^n_{>0}$ is the set of vectors whose $n$ coordinates are all positive. The **vanishing ideal** of $V_{>0}(I)$ is the ideal of all $h\in\mathbb R[x]$ with $h(x)=0$ for every $x\in V_{>0}(I)$. The system has **absolute concentration robustness (ACR)** in $X_i$ with ACR-value $\alpha>0$ if $x^*_i=\alpha$ for every positive steady state $x^*$, where $x^*_i$ is the $i$-th coordinate of $x^*$ (Shinar-Feinberg).

**Proposition.** $(G,\kappa)$ has ACR in $X_i$ iff $x_i-\alpha$ lies in the vanishing ideal of $V_{>0}(I)$ for some $\alpha>0$.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)

## Proof depends on

None.

## Sources

- L. D. García Puente, E. Gross, H. A. Harrington, M. Johnston, "Absolute concentration robustness: algebra and geometry", *Journal of Symbolic Computation* 128 (2025), 102398, Proposition 2.15, <https://doi.org/10.1016/j.jsc.2024.102398> (preprint arXiv:2401.00078).
