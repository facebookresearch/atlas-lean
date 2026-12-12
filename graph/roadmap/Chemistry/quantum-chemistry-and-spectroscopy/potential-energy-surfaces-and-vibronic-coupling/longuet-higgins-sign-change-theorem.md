# Longuet-Higgins sign-change theorem

If a real ground-state electronic wavefunction, continued continuously around a closed loop of nuclear configurations, returns with reversed sign, then every surface spanning the loop meets a ground-state degeneracy; for generic spanning discs the sign reverses iff they cross an odd number of conical intersections.

Let $M\subset\mathbb R^m$ be open and connected (internal nuclear coordinates) and let $H:M\to\mathcal S_n$ be continuous with values in the real symmetric $n\times n$ matrices, $n\ge2$ (a real representation of a time-reversal-invariant spin-free electronic Hamiltonian; the same conclusions hold for continuous families of real self-adjoint operators whose lowest eigenvalue is isolated wherever it is simple, with continuous spectral projector). Let $\lambda_1(R)\le\lambda_2(R)$ be the two lowest eigenvalues and $D=\{R\in M:\lambda_1(R)=\lambda_2(R)\}$, a closed set. On $M\setminus D$ the normalized real ground eigenvector is determined up to sign; these lines form a real line bundle $L\to M\setminus D$.

1. For every closed loop $\gamma:[0,1]\to M\setminus D$ there is a continuous normalized ground eigenvector $u(t)$ of $H(\gamma(t))$, and $u(1)=\pm u(0)$ with a sign $w(\gamma)\in\{\pm1\}$ independent of the choice of $u$. The map $\gamma\mapsto w(\gamma)$ is a homomorphism $\pi_1(M\setminus D)\to\{\pm1\}$ (the first Stiefel–Whitney class of $L$). In particular, if $w(\gamma)=-1$, then $\gamma$ is not contractible in $M\setminus D$: every continuous map $F$ from the closed unit disc to $M$ with $F|_{\partial}=\gamma$ meets $D$.
2. Let $H$ be $C^1$ and let $F$ be a $C^1$ map from the closed unit disc $\bar B$ to $M$ with $F|_{\partial\bar B}=\gamma$ and $F^{-1}(D)=\{p_1,\dots,p_r\}$ a finite set of interior points. Assume at each $p_j$ that $\lambda_1=\lambda_2<\lambda_3$ and that the pulled-back family $H\circ F$ is a transverse conical intersection at $p_j$ in the sense of the conical-intersection theorem (the forms $\ell_1,\ell_2$ of $H\circ F$ at $p_j$ are linearly independent on $\mathbb R^2$). Then

$$w(\gamma)=(-1)^{r}.$$

So the ground state changes sign around $\gamma$ exactly when the spanning disc crosses an odd number of conical intersections.

## Context

Graduate theoretical chemistry. This is the molecular geometric (Berry) phase for real Hamiltonians, equal to $\pi$ around a conical intersection, used to locate intersections without computing them directly and responsible for half-integer pseudo-rotational quantum numbers in $E\otimes e$ Jahn–Teller systems. A sign change detects degeneracies inside a loop even when the degeneracy itself is not sampled.

## Depends on

- [Von Neumann–Wigner non-crossing rule and Teller's conical intersections](von-neumann-wigner-non-crossing-and-conical-intersections.md)
- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Proof depends on

- [Von Neumann–Wigner non-crossing rule and Teller's conical intersections](von-neumann-wigner-non-crossing-and-conical-intersections.md)
- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Expansion

Part 1: on $M\setminus D$ the ground-state projector $P(R)$ is continuous (a simple eigenvalue isolated from the rest), so the unit vectors in its range form a double cover of $M\setminus D$; path lifting gives $u(t)$ and homotopy lifting shows $w$ depends only on the homotopy class. A null-homotopy in $M\setminus D$ would lift and force $w=+1$. Part 2: by the conical-intersection theorem, near $p_j$ the two lowest eigenvalues are governed by a $2\times2$ real matrix $\lambda I+aZ+bX$, where $Z$ has rows $(1,0)$, $(0,-1)$ and $X$ has rows $(0,1)$, $(1,0)$, with $(a,b)$ a local $C^1$ diffeomorphism image of a neighborhood of $p_j$. Writing $(a,b)=\rho(\cos\theta,\sin\theta)$, the lower eigenvector is $(-\sin\frac\theta2,\cos\frac\theta2)$, which reverses sign as $\theta$ increases by $2\pi$, so $w=-1$ around a small circle about $p_j$. In $\bar B\setminus\{p_j\}$ the boundary circle is homologous to the sum of the small circles, and $w$ is a homomorphism from first homology to $\{\pm1\}$. Needed: covering-space theory for double covers, continuity of spectral projectors, the local conical normal form, and first homology of a punctured disc.

## Sources

- Hugh Christopher Longuet-Higgins, *The intersection of potential energy surfaces in polyatomic molecules*, Proceedings of the Royal Society of London. A 344 (1975) 147–156, <https://doi.org/10.1098/rspa.1975.0095>.
