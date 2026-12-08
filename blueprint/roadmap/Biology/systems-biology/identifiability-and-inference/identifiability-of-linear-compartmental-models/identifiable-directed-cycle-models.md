# Identifiable directed-cycle models

This page asks which linear compartmental models on a directed cycle, with any numbers of input, output and leak compartments, have rate constants that noise-free input–output data determine up to finitely many possibilities.

**Setting.** A linear compartmental model on a directed graph $G$ with vertices $1,\dots,n$ has state $x\in\mathbb R^n$, dynamics $\dot x=Ax+u$ and outputs $y_i=x_i$ for $i\in\mathrm{Out}$, where inputs $u_j$ act only on compartments $j\in\mathrm{In}$. The compartmental matrix has $A_{ij}=k_{ij}$ for each edge $j\to i$, and $A_{jj}=-k_{0j}-\sum_{i}k_{ij}$, where $k_{0j}>0$ only for compartments $j\in\mathrm{Leak}$. The compartments in $\mathrm{Leak}$ are the model's leaks. Eliminating unobserved states gives input–output equations whose coefficients are polynomials in the rate constants. The model is *generically locally identifiable* if the coefficient map is generically finite-to-one, so that the rates are determined by noise-free input–output data up to finitely many possibilities.

A *directed-cycle model* is one whose graph $G$ is the directed cycle $1\to2\to\dots\to n\to1$ with $n\ge3$. Its rate constants are $k_{i+1,i}$ for the edge $i\to i+1$ (with $k_{n+1,n}:=k_{1n}$) and $k_{0i}$ for $i\in\mathrm{Leak}$, and compartment indices are taken mod $n$.

Such a model is *exceptional* (Ahmed et al., Definition 3.1) if there is an $i$ with $\mathrm{In}=\{i\}$, $\mathrm{Out}=\{i-1\}$, $|\mathrm{Leak}|=2$ and $i-1\in\mathrm{Leak}$. It is *leak-interlacing* (Ahmed et al., Definition 3.3) if it is not exceptional, and either $|\mathrm{Leak}|\le1$, or $\mathrm{Leak}=\{\ell_1<\ell_2<\dots<\ell_z\}$ with $z\ge2$ and, for every $\alpha=1,\dots,z$, the arc $\{\ell_\alpha+1,\ell_\alpha+2,\dots,\ell_{\alpha+1}\}$ meets $\mathrm{In}\cup\mathrm{Out}$ (with $\ell_{z+1}:=\ell_1$ and all indices taken mod $n$). Each arc contains its second leak but not its first.

**Theorem.** A directed-cycle model $1\to2\to\dots\to n\to1$ with $n\ge3$, with any numbers of inputs, outputs and leaks (at least one input and one output), is generically locally identifiable if and only if it is *leak-interlacing* (Ahmed et al., Definition 3.3 and Theorem 3.6).

The survey glosses leak-interlacing as "between any two leaks there is an output or an input", which is not the definition: for example, the $3$-cycle with $\mathrm{In}=\{1\}$, $\mathrm{Out}=\{3\}$ and $\mathrm{Leak}=\{1,3\}$ is exceptional and unidentifiable.

## Expansion

Generic local identifiability is equivalent to the Jacobian of the coefficient map having full rank at a generic parameter, which is how the classification is established in the works the survey cites. Intuitively, on a directed cycle two consecutive leaks with no measured compartment between them can be traded against the flow on the arc between them without changing the observed dynamics, which is the obstruction that leak-interlacing removes.

## Sources

- N. Meshkat, A. Shiu, "Structural Identifiability of Compartmental Models: Recent Progress and Future Directions", *Current Opinion in Systems Biology* 42 (2025), 100559, Theorem 5.1 (part 2), <https://doi.org/10.1016/j.coisb.2025.100559> (preprint arXiv:2507.04496).
- S. Ahmed, N. Crepeau, P. R. Dessauer Jr., A. Edozie, O. Garcia-Lopez, T. Grimsley, J. Lopez Garcia, V. Neri, A. Shiu, "Identifiability of directed-cycle and catenary linear compartmental models", *SIAM Journal on Applied Dynamical Systems* 25(1) (2026), 304–350, <https://doi.org/10.1137/25m1728636>; numbering as in arXiv:2412.05283v3 (Theorem 3.6, with Definitions 3.1 and 3.3).
