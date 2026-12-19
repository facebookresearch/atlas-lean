# Wilemski–Fixman Intrachain Closure Rate Theorem

For a reaction between two groups of a polymer whose configurations diffuse under a many-body Smoluchowski operator with a localized sink, the Wilemski–Fixman closure gives the mean reaction time as a sink term plus the time integral of the relaxing equilibrium sink–sink correlation function.

Let the chain configuration be $x\in\mathbb{R}^{m}$ with potential energy $U\in C^2(\mathbb{R}^m)$ such that $Z=\int e^{-\beta U}\,dx < \infty$, and equilibrium density $\psi_{\mathrm{eq}}=e^{-\beta U}/Z$ at temperature $T>0$, $\beta=1/(k_BT)$. Let $\mathcal{L}\psi=\nabla\cdot\bigl(\mathsf{D}(\nabla\psi+\beta\psi\nabla U)\bigr)$ be the Smoluchowski operator with a constant symmetric positive-definite diffusion matrix $\mathsf{D}$, and let $G(x,t\mid x_0)$ be its transition density. Let the sink function $S$ be bounded, measurable and nonnegative with $\langle S\rangle=\int S\psi_{\mathrm{eq}}\,dx>0$, let $k_0>0$ be the intrinsic sink strength, and let $\psi$ solve

$$
\partial_t\psi=\mathcal{L}\psi-k_0\,S(x)\,\psi,\qquad \psi(x,0)=\psi_{\mathrm{eq}}(x),
$$

with survival probability $Q(t)=\int\psi(x,t)\,dx$ and mean reaction time $\tau=\int_0^\infty Q(t)\,dt$. Define the equilibrium sink–sink correlation function

$$
C(t)=\iint S(x)\,G(x,t\mid x_0)\,S(x_0)\,\psi_{\mathrm{eq}}(x_0)\,dx\,dx_0,
$$

so that $C(0)=\langle S^2\rangle$ and $C(t)\to C(\infty)=\langle S\rangle^2$ as $t\to\infty$; assume $\int_0^\infty\bigl(C(t)-C(\infty)\bigr)\,dt < \infty$.

Theorem. Under the Wilemski–Fixman closure, which replaces $\psi(x,t)$ inside the sink term by $\psi_{\mathrm{eq}}(x)\,\nu(t)/\langle S\rangle$ with $\nu(t)=\int S\psi(x,t)\,dx$, the closed equation for $\nu$ has a unique solution, and the resulting mean reaction time and rate constant $k=1/\tau_{\mathrm{WF}}$ are

$$
\tau_{\mathrm{WF}}=\frac{1}{k}=\frac{1}{k_0\langle S\rangle}+\int_0^\infty\Bigl(\frac{C(t)}{C(\infty)}-1\Bigr)\,dt .
$$

Moreover, because $\mathcal{L}$ is self-adjoint in $L^2(\psi_{\mathrm{eq}}^{-1}dx)$, one has $C(t)\ge C(\infty)$ for all $t\ge 0$, so the integral is nonnegative and $\tau_{\mathrm{WF}}\ge 1/(k_0\langle S\rangle)$; as $k_0\to\infty$ the first term vanishes and $\tau_{\mathrm{WF}}$ tends to the diffusion-controlled value $\int_0^\infty\bigl(C(t)/C(\infty)-1\bigr)\,dt$.

## Context

The Wilemski–Fixman formula reduces a many-body diffusion-controlled reaction, such as polymer cyclization or loop formation in proteins, to a single equilibrium time-correlation function that is computable from chain models or simulation. It is the standard reference theory for end-to-end contact kinetics.

## Depends on

None.

## Proof depends on

None.

## Expansion

The exact Duhamel formula gives $\psi(t)=G(t)\psi_{\mathrm{eq}}-k_0\int_0^tG(t-t')\,S\,\psi(t')\,dt'$; inserting the closure, multiplying by $S$ and integrating gives the Volterra equation $\nu(t)=\langle S\rangle-\frac{k_0}{\langle S\rangle}\int_0^tC(t-t')\,\nu(t')\,dt'$, which Laplace transformation solves as $\hat\nu(s)=\langle S\rangle/\bigl(s(1+k_0\hat C(s)/\langle S\rangle)\bigr)$. Since $dQ/dt=-k_0\nu$, one has $\hat Q(s)=1/s-k_0\hat\nu(s)/s$, and writing $\hat C(s)=\langle S\rangle^2/s+\hat C_1(s)$ with $\hat C_1(0)=\int_0^\infty(C-C(\infty))\,dt$ and letting $s\to 0$ gives $\tau_{\mathrm{WF}}=\hat Q(0)$ as stated. Nonnegativity follows from the spectral representation $C(t)-C(\infty)=\int_{(0,\infty)}e^{-\lambda t}\,d\mu(\lambda)$ with a positive measure $\mu$, obtained from the spectral theorem for the self-adjoint nonpositive operator. Prerequisites are the Smoluchowski semigroup and its transition density, Duhamel's formula for bounded perturbations, Laplace transforms of Volterra convolution equations with a final-value theorem, and the spectral theorem for self-adjoint semigroups.

## Sources

- G. Wilemski and M. Fixman, Diffusion-controlled intrachain reactions of polymers. I Theory, J. Chem. Phys. 60 (1974) 866–877. [doi:10.1063/1.1681162](https://doi.org/10.1063/1.1681162)
