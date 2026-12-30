# Species–reaction graph criterion for unique equilibria (Craciun–Feinberg)

The SR graph of a reaction network is a signed, labelled bipartite multigraph with one vertex for each species and one for each reaction; an edge joins $S_i$ and $R_j$ when $\Gamma_{ij} \ne 0$, with the sign of $\Gamma_{ij}$ and label $|\Gamma_{ij}|$ (Banaji 2012, Section 3.1). In Banaji's formulation (Section 4), a cycle is an e-cycle if its parity $(-1)^{|C|/2}\operatorname{sign}(C)$ equals $1$ and an o-cycle otherwise; it is an s-cycle if the alternating product of its edge labels, $\prod_i \mathrm{lbl}(e_{2i-1}) - \prod_i \mathrm{lbl}(e_{2i})$, vanishes; and two cycles have S-to-R intersection if each component of their intersection is a path between a species vertex and a reaction vertex. Condition $(*)$ requires that all e-cycles be s-cycles and that no two e-cycles have S-to-R intersection. For reaction systems with outflow of every species, $\dot x = x_{\mathrm{in}} + \Gamma v(x) - Q(x)$, where $x_{\mathrm{in}}$ is a constant nonnegative vector, $v$ is continuously differentiable, and $Q(x) = (q_1(x_1), \ldots, q_n(x_n))$ with each $q_i$ continuously differentiable and $dq_i/dx_i > 0$ (Banaji 2012, Section 2.2, system (4)), whose kinetics are N1C (Banaji 2012, Section 2: with $V_{ji} = \partial v_j/\partial x_i$, $\Gamma_{ij}V_{ji} \le 0$ for all $i$ and $j$, and $\Gamma_{ij} = 0$ implies $V_{ji} = 0$), an SR graph satisfying $(*)$ makes the vector field injective (Banaji 2012, Proposition 1). Mass action and Michaelis–Menten kinetics are N1C provided no species occurs on both sides of any reaction (Banaji 2012, Section 2); when a species occurs on both sides, its net stoichiometric coefficient need not record how the rate depends on it, so N1C is then an independent hypothesis to check. An injective vector field has at most one zero, so injectivity excludes multiple equilibria, as in the result that [injectivity precludes multiple equilibria (Craciun–Feinberg)](injectivity-criterion-precludes-multistationarity-craciun-feinberg-i.md); Condition $(*)$ is therefore a graph-theoretic sufficient condition for injectivity, and hence for at most one equilibrium. For mass action kinetics in the continuous-flow stirred-tank reactor, this is the species–reaction graph theorem of Craciun and Feinberg (2006), whose case of natural-number coefficients is stated in the [species-reaction graph theorem for natural-number coefficients](../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/species-reaction-graph/not-has-capacity-for-multiple-equilibria.md).

## Depends on

- [Real Exponent Network](../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/real-exponent-network.md)
- [Reaction Vector](../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/reaction-vector.md)
- [Mass Action Field](../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/mass-action-field.md)
- [Injectivity precludes multiple equilibria (Craciun–Feinberg)](injectivity-criterion-precludes-multistationarity-craciun-feinberg-i.md)

## Proof depends on

- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Expansion

1. Definitions of the SR graph, its edge signs and labels, cycle parity, e-cycles, o-cycles, s-cycles and S-to-R intersection.
2. A formula for the Jacobian determinant as a sum indexed by SR-graph cycle structures.
3. Nonvanishing of the Jacobian determinant at every concentration and for all positive rate constants under condition $(*)$ and the stated N1C and outflow hypotheses.
4. Injectivity of the vector field under condition $(*)$ for N1C systems with outflow of every species, and the upper bound of one equilibrium for an injective vector field.
5. The Craciun–Feinberg mass-action criterion in terms of odd-cycles, stoichiometric cycles and even-cycles for complexes with nonnegative real coefficients beyond the [natural-number case](../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/species-reaction-graph/not-has-capacity-for-multiple-equilibria.md).
6. The upper bound of one nondegenerate positive equilibrium per stoichiometry class for systems without outflow (Banaji 2012, Section 5.1).

## Sources

- M. Banaji, Cycle structure in SR and DSR graphs: implications for multiple equilibria and stable oscillation in chemical reaction networks, in Transactions on Petri Nets and Other Models of Concurrency V, Lecture Notes in Computer Science, Springer (2012), 1–21; Sections 2–5 (including Section 5.1) and Proposition 1 in the numbering of the arXiv version, arXiv:1005.5472. <https://doi.org/10.1007/978-3-642-29072-5_1>
- Original result: G. Craciun and M. Feinberg, Multiple equilibria in complex chemical reaction networks: II. The species–reaction graph, SIAM J. Appl. Math. 66 (2006), 1321–1338. <https://doi.org/10.1137/050634177> The N1C formulation of the SR-graph criterion follows Banaji (2012, Proposition 1).
