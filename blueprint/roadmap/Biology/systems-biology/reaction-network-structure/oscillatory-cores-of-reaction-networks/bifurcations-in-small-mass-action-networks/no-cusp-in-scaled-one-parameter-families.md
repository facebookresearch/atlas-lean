# No cusp in scaled one-parameter families

This page concerns families of ODEs whose vector field is a family in one real parameter, scaled componentwise by a positive vector. It asks whether such a family can unfold a cusp bifurcation.

**Setting.** The family has the form $\dot y = \gamma \circ f(y, \beta)$, where $y$ lies in an open subset of $\mathbb{R}^n$, $f$ takes values in $\mathbb{R}^n$, and $\circ$ is the componentwise product of vectors. So the $i$-th component of the vector field is $\gamma_i f_i(y, \beta)$. The parameters are the positive scaling vector $\gamma \in \mathbb{R}^n_{>0}$ and the real number $\beta$. A cusp bifurcation is the codimension-two bifurcation of an equilibrium with a simple zero eigenvalue at which the quadratic coefficient of the fold normal form also vanishes. A bifurcation is unfolded by the parameters if the parameters $(\gamma, \beta)$ provide a versal unfolding of it. A versal unfolding is a parameter family through the bifurcating vector field from which every nearby family can be obtained, up to equivalence, by a change of parameters.

**Lemma.** A family $\dot y = \gamma \circ f(y, \beta)$ on an open subset of $\mathbb{R}^n$, with parameters $\gamma \in \mathbb{R}^n_{>0}$ (componentwise scaling) and $\beta \in \mathbb{R}$, cannot undergo a cusp bifurcation unfolded by its parameters.

## Expansion

The proof uses the Jacobian and the quadratic Taylor terms of the family to show that such a family cannot unfold a cusp.

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Bifurcations in planar, quadratic mass-action networks with few reactions and low molecularity", Nonlinear Dynamics 112 (2024) 21425–21448, Lemma 37 (Section 6), <https://doi.org/10.1007/s11071-024-10068-1> (PMC11466909).
