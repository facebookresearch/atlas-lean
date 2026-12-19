# Banaji-Donnell-Baigent theorem: P-matrix Jacobian structure gives injectivity and excludes multiple equilibria for any reaction kinetics

If the stoichiometry of a reaction system forces minus the Jacobian to be a P-matrix for all monotone kinetics, the vector field is injective and multiple positive equilibria are impossible.

Let $S\in\mathbb R^{n\times m}$ be a stoichiometric matrix and consider $x'=x_{\mathrm{in}}+Sv(x)-qx$ (a continuous-flow stirred tank with $q>0$) on $(0,\infty)^n$, where $v$ is $C^1$ with $\partial v_j/\partial x_i\ge0$ if species $i$ is a reactant of reaction $j$, $\le0$ if it is a product, and $0$ otherwise. A square real matrix is a P-matrix if all principal minors are positive and a $P_0$-matrix if all are nonnegative.

**Theorem (Banaji, Donnell and Baigent, 2007).** Under the hypotheses above, if $-SV$ is a $P_0$-matrix for every matrix $V$ with the sign pattern of $Dv$ (a condition checkable from $S$ alone, via strong sign determination), then the vector field $f(x)=x_{\mathrm{in}}+Sv(x)-qx$ is injective on $(0,\infty)^n$, so the system has at most one positive equilibrium:

$$
-S\,Dv(x)\in P_0\ \ \forall x\ \implies\ qI-S\,Dv(x)\in P\ \ \forall x\ \implies\ f\ \text{injective on}\ (0,\infty)^n .
$$

The second implication uses that adding a positive multiple of the identity to a $P_0$-matrix gives a P-matrix; the third applies the Gale-Nikaido theorem on the convex domain $(0,\infty)^n$ to $-f$, whose Jacobian $qI-S\,Dv(x)$ is a P-matrix, so $-f$ and hence $f$ is injective; for closed systems the analogous statement is formulated on stoichiometric classes.

## Depends on

None.

## Proof depends on

- [Injectivity precludes multiple equilibria (Craciun–Feinberg)](../../../../Biology/systems-biology/chemical-reaction-network-theory/injectivity-criterion-precludes-multistationarity-craciun-feinberg-i.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reaction systems with general monotone kinetics and the continuous-flow setting.
2. P- and P0-matrices; addition of positive diagonal matrices.
3. Combinatorial conditions on $S$ ensuring $-SV\in P_0$ for all admissible $V$.
4. Gale-Nikaido-type injectivity and exclusion of multiple equilibria.

## Sources

- [M. Banaji, P. Donnell and S. Baigent, *P matrix properties, injectivity, and stability in chemical reaction systems*, SIAM Journal on Applied Mathematics 67(6) (2007), 1523-1547.](https://doi.org/10.1137/060673412)
