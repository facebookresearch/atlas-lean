# Al-Radhawi–Angeli Piecewise-Linear Rate Lyapunov Theorem

A reaction network can carry a Lyapunov function that is piecewise linear in the reaction rates and valid for every monotone kinetics at once; its existence is checkable by linear programming and yields robust stability, and under a LaSalle condition uniqueness and global stability, of equilibria in each class.

Consider a network with species concentrations $x\in\mathbb{R}^n_{\ge 0}$, $\nu$ irreversible reactions (a reversible reaction is counted as two), stoichiometric matrix $\Gamma\in\mathbb{R}^{n\times\nu}$, and dynamics $\dot x=\Gamma R(x)$. The admissible kinetics class $\mathcal{K}$ consists of rate maps $R=(R_1,\dots,R_\nu)$ such that each $R_j$ is $C^1$, depends only on the concentrations of the reactants of reaction $j$, satisfies $\partial R_j/\partial x_i\ge 0$ for each reactant $X_i$ of reaction $j$ with strict inequality on $\mathbb{R}^n_{>0}$, and vanishes whenever the concentration of one of its reactants is $0$. The stoichiometric class of $x_0$ is $\mathcal{C}_{x_0}=(x_0+\mathrm{im}\,\Gamma)\cap\mathbb{R}^n_{\ge 0}$.

Let $C\in\mathbb{R}^{q\times\nu}$ have rows $c_1^{T},\dots,c_q^{T}$ and satisfy $\ker C=\ker\Gamma$, and define

$$
\tilde V(r)=\|Cr\|_\infty=\max_{1\le k\le q}|c_k^{T}r|,\qquad V_R(x)=\tilde V(R(x)).
$$

Then $V_R\ge 0$, and $V_R(x)=0$ if and only if $R(x)\in\ker\Gamma$, that is, if and only if $x$ is an equilibrium. The function $\tilde V$ induces a robust Lyapunov function if, for every $R\in\mathcal{K}$, the upper right Dini derivative of $V_R$ along solutions of $\dot x=\Gamma R(x)$ is $\le 0$ at every $x\in\mathbb{R}^n_{\ge 0}$.

**Theorem.** (i) For given $\Gamma$ and $C$, the property that $\tilde V$ induces a robust Lyapunov function is equivalent to a finite family of linear conditions on $\Gamma$, $C$ and the sign pattern of the reactant incidence, and can be decided by linear programming; the source also gives an iterative algorithm that searches for such $C$. (ii) Suppose $\tilde V$ induces a robust Lyapunov function and fix $R\in\mathcal{K}$ and $x_0$. Then the set $E$ of equilibria in $\mathcal{C}_{x_0}$ is Lyapunov stable. If in addition the LaSalle condition holds, meaning that within $\mathcal{C}_{x_0}$ the largest invariant subset of the zero set of the Dini derivative of $V_R$ consists of equilibria, then every solution in $\mathcal{C}_{x_0}$ converges to $E$ and every equilibrium isolated relative to $\mathcal{C}_{x_0}$ is asymptotically stable. If furthermore all trajectories are bounded and $E$ contains an equilibrium isolated relative to $\mathcal{C}_{x_0}$, then $E$ is a single point, which is globally asymptotically stable relative to $\mathcal{C}_{x_0}$.

## Context

Classical chemical stability results rely on mass-action structure and an entropy-like Lyapunov function; this approach instead certifies stability for whole families of monotone kinetics using only the network graph, and it covers networks of arbitrary deficiency.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the region of rate space where the index $k$ and sign $\pm$ attain the maximum, the Dini derivative of $V_R$ equals $\pm c_k^{T}\,\partial R/\partial x\,\Gamma R(x)$; since $\partial R/\partial x$ ranges over nonnegative matrices with the reactant sign pattern, robust nonincreasingness becomes a condition on finitely many polyhedral regions and sign patterns, which reduces to linear feasibility problems. The condition $\ker C=\ker\Gamma$ makes $V_R$ vanish exactly on equilibria, and Lyapunov stability, convergence via LaSalle's principle for Dini derivatives, and uniqueness of an isolated globally attracting equilibrium follow from the standard nonsmooth Lyapunov arguments. Needed sub-lemmas: Dini derivatives of maxima of $C^1$ functions, a nonsmooth LaSalle invariance principle, the region-wise sign analysis, and a connectedness argument that an isolated globally attracting equilibrium set is a singleton.

## Sources

- M. A. Al-Radhawi and D. Angeli, New approach to the stability of chemical reaction networks: Piecewise linear in rates Lyapunov functions, IEEE Trans. Automat. Control 61 (2016) 76–89, [doi:10.1109/tac.2015.2427691](https://doi.org/10.1109/tac.2015.2427691)
