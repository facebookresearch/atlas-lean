# One-reaction fully open networks: MSS criterion

This page asks when a fully open chemical reaction network with mass-action kinetics can have two or more positive steady states for some choice of rate constants. In such a network every species flows in and out, and only one further reaction, irreversible or reversible, occurs.

**Setting.** A chemical reaction network on species $X_1, \dots, X_s$ with mass-action kinetics is **fully open** if it contains the inflow and outflow reactions $0 \rightleftarrows X_i$ for every species (as in a continuous-flow stirred-tank reactor, or a cell with synthesis and degradation of every species). A *flow reaction* is an inflow $0 \to X_i$ or an outflow $X_i \to 0$. Every other reaction is a *non-flow reaction*. Write $x_i$ for the concentration of $X_i$ and $x = (x_1, \dots, x_s)$. Under mass-action kinetics, a reaction $y \to y'$ with complexes $y, y' \in \mathbb{Z}^s_{\ge 0}$ and positive rate constant $\kappa$ contributes $\kappa x^{y}(y'-y)$ to $\dot x$, where $x^y = x_1^{y_1}\cdots x_s^{y_s}$. Because the inflows span $\mathbb{R}^s$, the stoichiometric compatibility class is all of $\mathbb{R}^s_{\ge 0}$, the set of vectors with nonnegative entries. The network *admits multistationarity* (MSS) if for some choice of positive rate constants it has at least two positive steady states, that is, points $x$ with all $x_i > 0$ where $\dot x = 0$. A positive steady state is *nondegenerate* if the Jacobian matrix of the mass-action vector field at that point has image equal to the span of the reaction vectors $y'-y$. For a fully open network that span is all of $\mathbb{R}^s$, so the condition says that the Jacobian is invertible. A network admits nondegenerate MSS if it has multiple positive steady states and they are nondegenerate.

**Notation.** In the non-flow reaction $a_1X_1 + \cdots + a_sX_s \to b_1X_1 + \cdots + b_sX_s$, the nonnegative integers $a_1, \dots, a_s$ are the stoichiometric coefficients of $X_1, \dots, X_s$ in the reactant complex. The nonnegative integers $b_1, \dots, b_s$ are the stoichiometric coefficients of $X_1, \dots, X_s$ in the product complex. We write $a\cdot X = a_1X_1 + \cdots + a_sX_s$ and $b\cdot X = b_1X_1 + \cdots + b_sX_s$. The expression $\sum_{i:\ b_i > a_i} a_i$, also written $\sum_{i: b_i > a_i} a_i$, is the sum of the reactant coefficients $a_i$ over those indices $i$ with $b_i > a_i$. These are the species whose net amount the reaction increases, and an empty sum is $0$. In the same way, $\sum_{i: a_i > b_i} b_i$ is the sum of the product coefficients $b_i$ over those indices $i$ with $a_i > b_i$.

**Theorem.** (1) A fully open network whose only non-flow reaction is the irreversible reaction $a_1X_1 + \cdots + a_sX_s \ \longrightarrow\ b_1X_1 + \cdots + b_sX_s$ $(a_i, b_i \ge 0)$ admits MSS if and only if $\sum_{i:\ b_i > a_i} a_i > 1$, i.e. the species whose net amount increases are consumed with total molecularity more than one (an autocatalytic reaction of order exceeding one). (2) If the non-flow reaction is reversible, $a\cdot X \rightleftarrows b\cdot X$, the network admits MSS iff $\sum_{i: b_i > a_i} a_i > 1$ or $\sum_{i: a_i > b_i} b_i > 1$. In both cases the multistationary networks admit nondegenerate steady states.

## Depends on

- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Expansion

With one non-flow reaction of rate $\kappa x^{a}$, steady states satisfy $x_i = c_i + (b_i - a_i)\,\kappa x^a/k_i$ for flow constants, so each $x_i$ is an affine function of the single reaction flux $\xi = \kappa x^a$. MSS reduces to the scalar equation $\xi = \kappa\prod_i (c_i + d_i\xi)^{a_i}$ with $d_i = (b_i - a_i)/k_i$ having multiple positive roots. Factors with $d_i > 0$ make the right side convex and growing with total degree $\sum_{b_i > a_i}a_i$, so a line can cross it twice exactly when that degree exceeds one. Factors with $d_i < 0$ only bound the range. The condition identifies multistationarity with genuine autocatalysis.

## Sources

- Badal Joshi, "Complete characterization by multistationarity of fully open networks with one non-flow reaction", Applied Mathematics and Computation 219 (2013), 6931–6945, <https://doi.org/10.1016/j.amc.2013.01.027>; numbering as in arXiv:1207.6018: Theorem 4.1.
