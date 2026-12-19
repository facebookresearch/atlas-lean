# Real-exponent reaction network of an E-graph

For an E-graph `G` with vertex positions
$y_i$, `G.network` is the reaction network on the species $1, \dots, n$ with one reaction for each
edge $(i, j)$ of `G`, turning the source complex $y_i$ into the product complex $y_j$.

## Sources

- introduced here, for the reading of E-graphs as reaction networks in D. Rojas La Luz, P. Y. Yu and G. Craciun, *Generalized Lotka–Volterra systems and complex balanced polyexponential systems*, SIAM Journal on Applied Mathematics 86 (2026) 371–388; numbering of arXiv:2412.13367 (the version read), Section 2: by Remark 2.3, the function $f_{(G,\kappa)}$ of Definition 2.2 is the right-hand side of the mass-action system of this network, and the stoichiometric subspace (Definition 2.5) and weak reversibility (after Definition 2.1) are those of reaction network theory.
