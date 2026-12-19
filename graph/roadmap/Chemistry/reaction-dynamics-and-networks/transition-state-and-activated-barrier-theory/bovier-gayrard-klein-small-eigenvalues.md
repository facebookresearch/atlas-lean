# Bovier–Gayrard–Klein Small-Eigenvalue Asymptotics

For a reversible diffusion in a generic Morse landscape with $n$ local minima, the generator has exactly $n$ exponentially small eigenvalues, and each nonzero one is asymptotically the inverse of a mean metastable exit time given by the Eyring–Kramers formula.

Let $F\in C^3(\mathbb{R}^d)$ be a Morse function with finitely many critical points, $n\ge 2$ of which are local minima, satisfying the growth conditions $F(x)\to\infty$, $|\nabla F(x)|\to\infty$ and $|\nabla F(x)|-2\Delta F(x)\to\infty$ as $|x|\to\infty$. For $\varepsilon>0$ consider the diffusion $dX_t=-\nabla F(X_t)\,dt+\sqrt{2\varepsilon}\,dW_t$ with generator $L_\varepsilon=\varepsilon\Delta-\nabla F\cdot\nabla$, which is self-adjoint and nonpositive in $L^2(e^{-F/\varepsilon}dx)$ with discrete spectrum. For a finite set $M$ of minima and a minimum $m\notin M$, write $\tau_M$ for the hitting time of $\bigcup_{y\in M}B_\varepsilon(y)$ and $\mathbb{E}_m$ for expectation from $m$. Assume the generic hierarchy condition: the minima can be labelled $m_1,\dots,m_n$ so that, with $M_k=\{m_1,\dots,m_k\}$, the communication heights between $m_{k+1}$ and $M_k$ strictly exceed those of the deeper levels in the sense of the source, the relevant saddle $z_{k+1}$ (the lowest saddle connecting $m_{k+1}$ to $M_k$) is unique and nondegenerate of index one, and the barrier heights $F(z_{k+1})-F(m_{k+1})$ are distinct.

Theorem. Let $0=\lambda_1(\varepsilon) < \lambda_2(\varepsilon)\le\cdots$ be the eigenvalues of $-L_\varepsilon$ in increasing order. As $\varepsilon\downarrow 0$:

1. For $k=1,\dots,n-1$,

    $$
    \lambda_{k+1}(\varepsilon)=\frac{1}{\mathbb{E}_{m_{k+1}}\tau_{M_k}}\,\bigl(1+o(1)\bigr).
    $$

2. The exit times satisfy the Eyring–Kramers formula

$$
\mathbb{E}_{m_{k+1}}\tau_{M_k}=\frac{2\pi}{|\mu(z_{k+1})|}\sqrt{\frac{|\det\nabla^2F(z_{k+1})|}{\det\nabla^2F(m_{k+1})}}\;e^{(F(z_{k+1})-F(m_{k+1}))/\varepsilon}\,\bigl(1+o(1)\bigr),
$$

where $\mu(z_{k+1}) < 0$ is the unique negative eigenvalue of $\nabla^2F(z_{k+1})$; in particular $\lambda_2,\dots,\lambda_n$ are exponentially small.
3. There are constants $C,a>0$ independent of $\varepsilon$ with $\lambda_{n+1}(\varepsilon)\ge C^{-1}\varepsilon^{a}$, so the $n$ small eigenvalues are separated from the rest of the spectrum.

The source gives explicit relative error bounds of order a power of $\varepsilon$ times a power of $|\ln\varepsilon|$ in place of the $o(1)$ terms, and shows that the corresponding eigenfunctions are close to equilibrium potentials (committor functions) of the metastable sets.

## Context

This theorem makes rigorous the identification of chemical rate constants with the low-lying spectrum of the generator of the underlying dynamics, the basis of spectral and Markov-state-model approaches to rare-event kinetics. It is the sharp multi-well form of the Eyring–Kramers law.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof is potential-theoretic: mean hitting times are expressed as ratios of an equilibrium-measure-weighted mass to capacities, capacities between $\varepsilon$-balls at minima are estimated sharply from above and below by the Dirichlet and Thomson variational principles with test functions built from the linearization at the saddle, and Laplace's method evaluates the masses. The small eigenvalues are then characterized by a reduction to an $n\times n$ generalized eigenvalue problem built from capacities and equilibrium potentials, whose hierarchical structure under the genericity assumption gives the stated asymptotics; a priori spectral bounds for the remaining eigenvalues come from Dirichlet–Poincaré inequalities away from the minima. Prerequisites are the potential theory of reversible diffusions (equilibrium potentials, capacities, Dirichlet and Thomson principles), sharp capacity estimates near index-one saddles, multidimensional Laplace asymptotics, Morse-theoretic structure of the metastable hierarchy, and spectral perturbation estimates for self-adjoint operators with exponentially small eigenvalues.

## Sources

- A. Bovier, V. Gayrard and M. Klein, Metastability in reversible diffusion processes II: Precise asymptotics for small eigenvalues, J. Eur. Math. Soc. 7 (2005) 69–99. [doi:10.4171/jems/22](https://doi.org/10.4171/jems/22)
