# Metabolite polytope and enzyme cost function

For given fluxes, the metabolite polytope is the set of log-concentration profiles within physiological bounds at which every active reaction runs down its Gibbs-energy gradient, and the enzyme cost function assigns to each such profile the weighted total enzyme amount needed to carry the fluxes under separable rate laws.

**Setting.** A metabolic network has metabolites $i=1,\dots,m$ and reactions $l=1,\dots,r$ with stoichiometric coefficients $n_{il}$. Fix a flux profile $v$ in which every reaction considered is active and oriented so that $v_l>0$, standard transformed reaction Gibbs energies $\Delta_rG'^{\circ}_l$, the product $RT>0$, and bounds $x^{\min}_i\le x^{\max}_i$. Write $x_i=\ln(c_i/c^\sigma)$ for metabolite concentrations $c_i>0$ relative to a standard concentration $c^\sigma$, the same standard concentration with respect to which the $\Delta_rG'^{\circ}_l$ are defined, and define the driving force

$$
\Theta_l(x)=-\Bigl(\frac{\Delta_rG'^{\circ}_l}{RT}+\sum_i n_{il}\,x_i\Bigr).
$$

**Definition.**

1. The **metabolite polytope** of $v$ is $P=\{x\in\mathbb R^m: x^{\min}_i\le x_i\le x^{\max}_i\ \text{for all } i,\ \Theta_l(x)\,v_l>0\ \text{for all } l\}$, which, with all $v_l>0$, is $\{x: x^{\min}\le x\le x^{\max},\ \Theta_l(x)>0\ \text{for all } l\}$.
2. Suppose each reaction has a separable rate law $v_l=E_l\,k^+_{\mathrm{cat},l}\,\eta^{\mathrm{rev}}_l(x)\,\eta^{\mathrm{kin}}_l(x)$ with enzyme level $E_l$, forward catalytic constant $k^+_{\mathrm{cat},l}>0$, reversibility factor $\eta^{\mathrm{rev}}_l(x)=1-e^{-\Theta_l(x)}$ and a kinetic factor $\eta^{\mathrm{kin}}_l(x)\in(0,1]$. With enzyme burdens $h_{E_l}>0$, the **enzyme cost function** on $P$ is

$$
q(x,v)=\sum_l h_{E_l}\,\frac{v_l}{k^+_{\mathrm{cat},l}\,\eta^{\mathrm{rev}}_l(x)\,\eta^{\mathrm{kin}}_l(x)},
$$

the burden-weighted sum of the enzyme demands $E_l(x,v_l)$ obtained by solving the rate laws for the enzyme levels.

$P$ is a convex set cut out by finitely many linear inequalities, the thermodynamic ones strict. It is empty exactly when no profile within the bounds makes all prescribed flux directions thermodynamically feasible. On $P$ every $\Theta_l>0$, so $\eta^{\mathrm{rev}}_l\in(0,1)$ and $q$ is finite; $q$ grows without bound as $x$ approaches a point where some $\Theta_l=0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Faces.* The source calls the faces from the bounds $x^{\min},x^{\max}$ P-faces and those where some reaction is at equilibrium, $\Theta_l=0$, E-faces; the E-faces belong to the closure of $P$ but not to $P$, and enzyme cost diverges there because $\eta^{\mathrm{rev}}_l\to0$.

*Printed sign.* The source states the thermodynamic condition as $\Theta_l\,v_l>0$ with $\Theta_l=-\Delta_rG'_l/RT$ and then prints it as $\operatorname{sign}(v_l)=\operatorname{sign}(\Delta_rG'^{\circ}_l/RT+\sum_in_{il}x_i)$, which has the opposite sign; the page follows $\Theta_l\,v_l>0$, the form the source uses in its definitions and in its cost function, and does not use the printed sign identity.

*Held clause: convexity of the cost.* The source states that $q(\cdot,v)$ is convex on $P$ for its family of separable rate laws, with the proof in its first supporting text, and that some of its simplified cost functions are strictly convex. That supporting text and the exact rate-law hypotheses of the proof have not been read, so convexity is not stated here. The closely related convexity statement for convenience-type rate laws on the [specific-flux page](../../../../systems-biology/metabolic-networks/specific-flux-optimization-by-enzyme-expression-control/specific-flux-maximization-as-enzyme-cost-minimization-over-metabolites.md) rests on another source.

*Related feasibility criterion.* The [loopless-flux alternative](../../../../systems-biology/metabolic-networks/thermodynamic-loop-law-in-constraint-based-models/loopless-flux-constraint-is-equivalent-to-absence-of-loops.md) characterizes existence of sign-compatible reaction forces in the stoichiometric row space. That homogeneous, unbounded problem differs from the affine driving forces and concentration bounds defining $P$ here.

## Sources

- E. Noor, A. Flamholz, A. Bar-Even, D. Davidi, R. Milo and W. Liebermeister, *The protein cost of metabolic fluxes: prediction from enzymatic rate laws and cost minimization*, PLOS Computational Biology 12 (2016) e1005167, <https://doi.org/10.1371/journal.pcbi.1005167>, read in the published open-access version (PubMed Central PMC5094713): Results, "Enzyme cost as a function of metabolite profiles", Eqs. (3)–(6) and Table 1 (symbols, $x_i=\ln(c_i/c^\sigma)$, $\Theta_l$); Materials and Methods, "Metabolite polytope and enzyme cost functions" (bounds, $\Theta_l v_l>0$, P- and E-faces, the printed sign identity) and "Enzyme cost minimization can be formulated as a convex optimality problem for metabolite levels" (held convexity clause).
