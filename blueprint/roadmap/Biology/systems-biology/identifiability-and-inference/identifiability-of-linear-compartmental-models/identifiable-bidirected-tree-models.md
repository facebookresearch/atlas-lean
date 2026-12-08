# Identifiable bidirected-tree models

This page asks which linear compartmental models on a bidirected tree, with one input compartment and one output compartment, have rate constants that noise-free input–output data determine up to finitely many possibilities.

**Setting.** A linear compartmental model on a directed graph $G$ with vertices $1,\dots,n$ has state $x\in\mathbb R^n$, dynamics $\dot x=Ax+u$ and outputs $y_i=x_i$ for $i\in\mathrm{Out}$, where inputs $u_j$ act only on compartments $j\in\mathrm{In}$. The compartmental matrix has $A_{ij}=k_{ij}$ for each edge $j\to i$, and $A_{jj}=-k_{0j}-\sum_{i}k_{ij}$, where $k_{0j}>0$ only for compartments $j\in\mathrm{Leak}$. The compartments in $\mathrm{Leak}$ are the model's leaks. Eliminating unobserved states gives input–output equations whose coefficients are polynomials in the rate constants. The model is *generically locally identifiable* if the coefficient map is generically finite-to-one, so that the rates are determined by noise-free input–output data up to finitely many possibilities.

A *bidirected-tree model* is one whose graph $G$ is obtained from an undirected tree by making each edge present in both directions. When the model has one input and one output, $\mathrm{In}=\{j\}$ and $\mathrm{Out}=\{p\}$, the *distance from the input compartment to the output compartment* is the number of edges in the unique directed path in $G$ from compartment $j$ to compartment $p$.

**Theorem.** A bidirected-tree model (each edge of a tree present in both directions) with one input and one output is generically locally identifiable if and only if it has at most one leak and the distance from the input compartment to the output compartment is at most $1$.

## Expansion

For one input and one output in compartment $i$ and $j$, the input–output equation is $\det(\partial I-A)\,y_j=(-1)^{i+j}\det\big((\partial I-A)^{(i,j)}\big)u_i$, so its coefficients are the characteristic-polynomial coefficients of $A$ and of the submatrix obtained by deleting row $i$ and column $j$. Generic local identifiability is equivalent to the Jacobian of this coefficient map having full rank at a generic parameter, which is how the classification is established in the works the survey cites.

## Sources

- N. Meshkat, A. Shiu, "Structural Identifiability of Compartmental Models: Recent Progress and Future Directions", *Current Opinion in Systems Biology* 42 (2025), 100559, Theorem 5.1 (part 1), <https://doi.org/10.1016/j.coisb.2025.100559> (preprint arXiv:2507.04496).
- S. Ahmed, N. Crepeau, P. R. Dessauer Jr., A. Edozie, O. Garcia-Lopez, T. Grimsley, J. Lopez Garcia, V. Neri, A. Shiu, "Identifiability of directed-cycle and catenary linear compartmental models", *SIAM Journal on Applied Dynamical Systems* 25(1) (2026), 304–350, <https://doi.org/10.1137/25m1728636>; numbering as in arXiv:2412.05283v3 (Proposition 2.22).
