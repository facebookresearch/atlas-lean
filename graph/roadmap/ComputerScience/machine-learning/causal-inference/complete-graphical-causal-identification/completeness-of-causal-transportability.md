# Completeness of the transportability algorithm for causal effects

Causal effects can be transported from a source domain with experiments to a target domain with observations exactly when the sID algorithm succeeds on the selection diagram, so sID is sound and complete for transportability.

**Theorem (Bareinboim–Pearl).** Let $D$ be a selection diagram over observed variables $V$ with finite value sets of at least two elements: an ADMG together with selection nodes $S$ pointing to the variables whose mechanisms may differ between a source domain $\Pi$ and a target domain $\Pi^\ast$, all other mechanisms and the latent structure being shared. Assume available, from $\Pi$, the experimental distributions $P_z(v_{V\setminus Z})=P(V\setminus Z=v_{V\setminus Z}\mid\mathrm{do}(z))$ for all $Z\subseteq V$ and values $z$, each strictly positive on the unfixed variables, and, from $\Pi^\ast$, the strictly positive observational law $P^\ast(v)$. The effect $P^\ast(y\mid\mathrm{do}(x))$ is transportable if it is equal in all pairs of source–target models compatible with $D$ that agree on the available distributions. Then $P^\ast(y\mid\mathrm{do}(x))$ is transportable if and only if the sID algorithm returns an expression for it; Transport through an S-admissible set of pre-treatment covariates, with its own support conditions, is the special case stated on the linked page.

## Expansion

sID follows ID, but for each c-component it tries to compute the factor from $P^\ast$, and it uses the source experiments only for a factor that is invariant, that is, when no selection node points into the component; when both fail, the source exhibits a graphical obstruction built from rooted selection forests, from which two non-transporting pairs of models are built; that obstruction is not stated here. A good expansion adds pages for selection diagrams, the sID recursion, s*-hedges and the model-pair construction.

## Depends on

- [Transport formula for S-admissible pretreatment covariates](../../probabilistic-graphical-models/s-admissible-transport-formula.md)
- [Soundness of the ID algorithm](../../probabilistic-graphical-models/soundness-of-the-id-algorithm.md)
- [C-components of an acyclic directed mixed graph](../latent-projection-and-c-components/c-components.md)

## Proof depends on

- [Transport formula for S-admissible pretreatment covariates](../../probabilistic-graphical-models/s-admissible-transport-formula.md)
- [Soundness of the ID algorithm](../../probabilistic-graphical-models/soundness-of-the-id-algorithm.md)
- [C-components of an acyclic directed mixed graph](../latent-projection-and-c-components/c-components.md)
- [Hedge criterion: a hedge for the exact query blocks identification and ID fails only at hedges](hedge-criterion-for-non-identifiability.md)

## Sources

- E. Bareinboim, J. Pearl, *Transportability of causal effects: completeness results*, Proceedings of the AAAI Conference on Artificial Intelligence 26(1):698-704, 2012. Section 4 (sID algorithm, soundness and completeness). <https://doi.org/10.1609/aaai.v26i1.8232>
