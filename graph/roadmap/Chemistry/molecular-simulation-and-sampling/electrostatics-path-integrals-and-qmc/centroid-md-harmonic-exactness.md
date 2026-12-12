# Centroid Molecular Dynamics Exactness for Harmonic Systems

In centroid molecular dynamics the path centroid moves classically on the potential of mean force defined by the Feynman centroid density, and this dynamics conserves the exact quantum centroid distribution. For a harmonic oscillator, its centroid position and momentum autocorrelation functions equal the exact Kubo-transformed ones.

Consider one degree of freedom with mass $m>0$, inverse temperature $\beta>0$, a potential $V\in C^2(\mathbb{R})$ bounded below with $e^{-\beta V}$ integrable, $\hat H=\hat p^2/(2m)+V(\hat q)$, and $Z=\operatorname{Tr}e^{-\beta\hat H}<\infty$. For $P\ge1$ beads with $q_{P+1}=q_1$, let

$$
\Phi_P(\mathbf{q})=\sum_{k=1}^P\Bigl(\frac{mP}{2\beta^2\hbar^2}(q_k-q_{k+1})^2+\frac1PV(q_k)\Bigr),\qquad\bar q=\frac1P\sum_{k=1}^Pq_k .
$$

The Feynman centroid density is the limit, assumed to exist and to be positive and continuously differentiable,

$$
\rho_c(x)=\lim_{P\to\infty}\Bigl(\frac{mP}{2\pi\beta\hbar^2}\Bigr)^{P/2}\int_{\mathbb{R}^P}\delta(x-\bar q)\,e^{-\beta\Phi_P(\mathbf{q})}\,d\mathbf{q},
$$

so that $\int\rho_c\,dx=Z$. The centroid potential of mean force is $V_c(x)=-\beta^{-1}\log\rho_c(x)$, defined up to an additive constant. Centroid molecular dynamics (CMD) is the Hamiltonian flow $\Phi^c_t$ of $H_c(p,x)=p^2/(2m)+V_c(x)$, assumed global. Let $\langle\cdot\rangle_c$ be expectation under the probability density proportional to $e^{-\beta H_c}$, and define $C^{\mathrm{CMD}}_{xx}(t)=\langle x\cdot(x\circ\Phi^c_t)\rangle_c$ and $C^{\mathrm{CMD}}_{pp}(t)=\langle p\cdot(p\circ\Phi^c_t)\rangle_c$. Let $K_{qq}$ and $K_{pp}$ be the exact Kubo-transformed autocorrelation functions of $\hat q$ and $\hat p$.

**Theorem.** (a) The density $e^{-\beta H_c}$ is invariant under $\Phi^c_t$, and its position marginal is proportional to the exact centroid density $\rho_c$. Hence CMD conserves the quantum centroid distribution, and $C^{\mathrm{CMD}}_{xx}(0)=K_{qq}(0)$ and $C^{\mathrm{CMD}}_{pp}(0)=K_{pp}(0)=m/\beta$.

(b) If $V(q)=\frac12m\omega^2q^2$ with $\omega>0$, then $V_c(x)=\frac12m\omega^2x^2+\mathrm{const}$, and for all $t\in\mathbb{R}$

$$
C^{\mathrm{CMD}}_{xx}(t)=K_{qq}(t)=\frac{\cos\omega t}{\beta m\omega^2},\qquad C^{\mathrm{CMD}}_{pp}(t)=K_{pp}(t)=\frac{m\cos\omega t}{\beta}.
$$

## Context

Centroid molecular dynamics was one of the first practical methods for approximating quantum time correlation functions with classical trajectories. Its conservation of the centroid distribution and its exactness for harmonic systems are the basic consistency guarantees behind its use for vibrational spectra and transport.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (a) follows from Liouville's theorem and conservation of $H_c$. The centroid identity $K_{qq}(0)=\int x^2\rho_c\,dx/\int\rho_c\,dx$ follows because, for position operators, the Kubo-transformed second moment at $t=0$ is the imaginary-time average $\langle\bar q^2\rangle$ in the continuum limit. The momentum identity uses that the Kubo-transformed $\langle\hat p^2\rangle$ equals $m/\beta$ exactly. For (b), the discretized action is quadratic and the centroid mode decouples from the internal normal modes, so the conditional integral over internal modes is a Gaussian constant independent of $x$. Then $\rho_c(x)\propto e^{-\beta m\omega^2x^2/2}$ for every $P$, and the classical oscillator solution reproduces the exact Kubo correlations of the quantum oscillator. Prerequisites: existence of the continuum centroid density (Feynman-Kac with a centroid constraint), the normal-mode decomposition of the ring polymer, Liouville's theorem, and the closed-form Kubo correlation functions of the quantum harmonic oscillator.

## Sources

- J. Cao, G. A. Voth, The formulation of quantum statistical mechanics based on the Feynman path centroid density. II. Dynamical properties, J. Chem. Phys. 100 (1994) 5106-5117. [doi:10.1063/1.467176](https://doi.org/10.1063/1.467176)
