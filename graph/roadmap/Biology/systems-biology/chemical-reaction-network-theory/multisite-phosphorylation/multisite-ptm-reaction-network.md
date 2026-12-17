# Reaction networks for multisite post-translational modification

A multisite post-translational modification network has three pairwise disjoint finite sets of species: free enzymes $E_1,\ldots,E_L$, substrate modforms $S_1,\ldots,S_N$, and enzyme–substrate complexes $Y_1,\ldots,Y_P$, with $L,N,P\ge 1$. A modform is a whole-molecule modification state of a substrate. Each member $T$ of a nonempty finite collection $\mathcal T$ of subnetworks has one enzyme index $w(T)\in\{1,\ldots,L\}$, a nonempty modform index set $\sigma(T)\subseteq\{1,\ldots,N\}$, and a nonempty complex index set $\gamma(T)\subseteq\{1,\ldots,P\}$. The sets $\sigma(T)$ cover all modform indices, and the sets $\gamma(T)$ partition the complex indices. Enzymes and modforms may be shared between subnetworks.

The reactions in $T$ may be bindings $E_{w(T)}+S_u\to Y_j$, releases $Y_j\to E_{w(T)}+S_u$, or conversions $Y_i\to Y_j$, with $u\in\sigma(T)$ and $i,j\in\gamma(T)$; identity reactions are omitted. Write $a^T_{u,j}$, $b^T_{u,j}$, and $c^T_{i,j}$ for their respective rate constants. Present reactions have positive constants; missing reactions have coefficient zero in formulas. Donor concentrations are not dynamical variables and their effects are absorbed into the rate constants. The system uses the mass-action vector field of these reactions. Write $e_w,s_u,y_j$ for the concentrations of $E_w,S_u,Y_j$, respectively. A real algebraic steady state is a real assignment to these coordinates at which the vector field vanishes.

## Depends on

- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

None.

## Sources

- M. Thomson and J. Gunawardena, The rational parameterisation theorem for multisite post-translational modification systems, J. Theor. Biol. 261 (2009), 626–636, doi:10.1016/j.jtbi.2009.09.003, §3.1, equations (9)–(12).
