# Sufficient ideal-membership conditions for ACR

This page asks which membership tests in the steady-state ideal of a mass-action system, or in its saturation by the product of all concentrations, guarantee absolute concentration robustness (ACR) in a given species.

Let $G$ be a chemical reaction network with species $X_1,\dots,X_n$, and let $(G,\kappa)$ be the mass-action system with positive rate constants $\kappa$. Write $x=(x_1,\dots,x_n)$ for the concentration vector. Here $x_i$ is the concentration of species $X_i$, and it is also the $i$-th variable of the polynomial ring $\mathbb R[x]=\mathbb R[x_1,\dots,x_n]$. Write $\dot x=f_\kappa(x)$ for the mass-action ODEs, whose right-hand sides are the polynomials $f_\kappa(x)_1,\dots,f_\kappa(x)_n$. The **steady-state ideal** is $I=I(G,\kappa)=\langle f_\kappa(x)_1,\dots,f_\kappa(x)_n\rangle\subseteq\mathbb R[x]$. A positive steady state is a point $x^*\in\mathbb R^n_{>0}$ with $f_\kappa(x^*)=0$, where $\mathbb R^n_{>0}$ is the set of vectors whose $n$ coordinates are all positive. The system has **absolute concentration robustness (ACR)** in $X_i$ with ACR-value $\alpha>0$ if $x^*_i=\alpha$ for every positive steady state $x^*$, where $x^*_i$ is the $i$-th coordinate of $x^*$ (Shinar-Feinberg).

The **saturation** of $I$ by $x_1\cdots x_n$ is $I:(x_1\cdots x_n)^\infty=\{h\in\mathbb R[x]: (x_1\cdots x_n)^k h\in I\text{ for some integer }k\ge0\}$. $\mathbb R[x_i]$ is the ring of polynomials in the single variable $x_i$, so $I\cap\mathbb R[x_i]$ is the set of polynomials of $I$ that involve only $x_i$. In conditions (1) and (2) below, $\alpha$ is a positive real number.

**Proposition.** Let $i\in\{1,\dots,n\}$. ACR in $X_i$ holds if (1) $x_i-\alpha\in I$ for some $\alpha>0$; or (2) $x_i-\alpha\in I:(x_1\cdots x_n)^\infty$ (saturation); or (3) some $g\in I\cap\mathbb R[x_i]$ has a unique positive root.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)

## Proof depends on

None.

## Sources

- L. D. García Puente, E. Gross, H. A. Harrington, M. Johnston, "Absolute concentration robustness: algebra and geometry", *Journal of Symbolic Computation* 128 (2025), 102398, Proposition 3.7, <https://doi.org/10.1016/j.jsc.2024.102398> (preprint arXiv:2401.00078).
