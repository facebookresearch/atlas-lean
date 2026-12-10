# Monomolecular networks are not nondegenerately multistationary

Let $G$ be a reaction network with species $x \in \mathbb{R}^s_{\ge 0}$, stoichiometric subspace $S = \operatorname{span}\{y' - y : y \to y' \in G\}$, and mass-action vector field $f_\kappa$ for positive rate constants $\kappa$. Stoichiometric compatibility classes are $P = (x_0 + S) \cap \mathbb{R}^s_{\ge 0}$. A steady state $x^*$ is **nondegenerate** if $\operatorname{Im}\big(df_\kappa(x^*)|_S\big) = S$. $G$ is **nondegenerately multistationary** if for some $\kappa > 0$ some class $P$ contains at least two nondegenerate positive steady states.

**Proposition.** If every reactant complex of $G$ is either a single species with coefficient one or the zero complex, then $G$ is not nondegenerately multistationary.

## Remarks

The source's claims beyond the statement above.

Gross, Harrington, Meshkat and Shiu, Section 5.2, Remark 5.4: "We can not remove ‘nondegenerately’ from the statement of Proposition 5.3. This fact was illustrated by Joshi and Shiu (2017) via the network $G = \{0 \leftarrow A \to 2A\}$. Its only reactant, $A$, is monomolecular. If the two rate constants are equal, then every positive value of $x_A$ is a degenerate steady state. When the two rate constants differ, then the resulting system admits no positive steady states. Thus, $G$ is multistationary, but only degenerately so."

Gross, Harrington, Meshkat and Shiu, Section 5.3, Example 5.5: "(Having a multistable subnetwork does *not* imply multistability.) The following network is multistable (Joshi 2013):"

$$0 \leftrightarrow A \quad 2A \leftrightarrow 3A.$$

"However, adding the reaction $A \to B$ to the network yields a network with no positive steady states (for any choice of rate constants). Indeed, the concentration of $B$ goes to $\infty$."

## Sources

- E. Gross, H. Harrington, N. Meshkat and A. Shiu, "Joining and decomposing reaction networks", Journal of Mathematical Biology (2020), Section 5 (Definitions 5.1–5.2, Proposition 5.3, Remark 5.4, Example 5.5), <https://doi.org/10.1007/s00285-020-01477-y>.
