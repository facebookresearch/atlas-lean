# Parallel-line steady states of the anisotropic interaction model

**Model.** $N$ particles at positions $x_j(t)$ on the unit torus $\mathbb T^2$ move by

$$
\frac{dx_j}{dt}=\frac1N\sum_{k\ne j}F\big(x_j-x_k,T(x_j)\big),
$$

where $T(x)=\chi\,s(x)\otimes s(x)+l(x)\otimes l(x)$, $\chi\in[0,1]$, is a stress tensor field built from orthonormal vector fields $s$ (smallest stress) and $l$ (largest stress). Two force families are considered:
- *Kücken–Champod type*: $F(d,T)=f_R(|d|)\,d+f_A(|d|)\,T\,d$ for coefficient functions $f_R$, $f_A$ (repulsion $f_R(|d|)\,d$ and attraction $f_A(|d|)\,T\,d$), so that the force coefficient is $f_R+f_A$ along $l$ and $f_R+\chi f_A$ along $s$. Kücken and Champod's own coefficients, $f_R(\rho)=(\alpha\rho^2+\beta)e^{-e_R\rho}$ and $f_A(\rho)=-\gamma\rho e^{-e_A\rho}$ cut off at $1/2$, are one instance;
- *Directional type*: $F(d,T)=f_s(|d|)(s\cdot d)\,s+f_l(|d|)(l\cdot d)\,l$, with separate radial coefficients along $s$ and $l$ (for instance exponentially damped oscillatory profiles).

Forces have finite range on the torus, $F(x-x',T(x))=0$ for $|x-x'|\ge 1/2$. The model is the overdamped limit of Newtonian particles with friction, and for $\chi=1$ the Kücken–Champod force reduces to an isotropic gradient flow.

**Proposition.** Let $T$ be spatially homogeneous with $s=(0,1)$ and $l=(1,0)$. Let $d\in(0,1]$ with $n=1/d\in\mathbb N$ and let $N$ be a positive multiple of $n$. Then the $n$ parallel equidistant vertical lines at spacing $d$, each carrying $N/n$ particles uniformly spaced along it at the same heights on every line, namely the particles at $\bar x_j=\frac1N\big(j-j\bmod\frac Nn,\;n\,(j\bmod\frac Nn)\big)$ for $j=0,\dots,N-1$, form a steady state for either force family.

## Remarks

**The source's version.** B. Düring, C. Gottschlich, S. Huckemann, L. M. Kreusser and C.-B. Schönlieb, arXiv:1711.07417v1, Proposition 3.1: "Given $d \in (0, 1]$ such that $n := \frac{1}{d} \in \mathbb{N}$ and let $N \in \mathbb{N}$ be given such that $\frac{N}{n} \in \mathbb{N}$. Then $n$ parallel equidistant vertical lines of distance $d$ of uniformly distributed particles along each line are a steady state to the particle model (1.1) for forces of the form (1.2) or (1.3) where the repulsion and attraction forces are of the form (1.5) and (1.6), respectively."

The source leaves implicit that the particles sit at the same heights on every line: in the proof of Proposition 3.1 it writes "Without loss of generality we assume that the positions of the particles are given by" the positions $\bar x_j$ of the proposition above.

**The source's claims beyond the statement above.** Section 3.1: "For spatially homogeneous tensor fields $T$ it is sufficient to restrict ourselves to the tensor field given by $s = (0, 1)$ and $l = (1, 0)$ since stationary solutions to the Kücken-Champod model for any other tensor field can be obtained by coordinate transform [11]." and "Further note that steady states are translation invariant, i.e. if $x_1, \dots, x_N$ is a steady state, so is $x_1 + z, \dots, x_N + z$ for any $z \in \mathbb{R}^2$."

## Sources

- B. Düring, C. Gottschlich, S. Huckemann, L. M. Kreusser, C.-B. Schönlieb, "An Anisotropic Interaction Model for Simulating Fingerprints", arXiv:1711.07417v1 (2017), Section 1 (particle model and forces), Section 2 (Kücken–Champod and bio-inspired force coefficients, general setting), Section 3.1 (Proposition 3.1), <https://doi.org/10.48550/arXiv.1711.07417>; refereed version: Journal of Mathematical Biology 78 (2019), no. 7, 2171–2206, <https://doi.org/10.1007/s00285-019-01338-3>.
