# The decrement event model

For agents $0,1,2$ and $p\in\{p_1,p_2,p_3,r\}$, the event model $\mathrm{META\text{-}DEC}(p)$ consists of a single event. Its precondition is

$$
p\land\neg\lambda_0(p)\land\neg\mu_0(p)\land\neg\tau_0(p),
$$

where $\lambda_0,\mu_0,\tau_0$ are the initial [path formulas](path-formulas.md). Each agent's relation is the identity on the singleton, and the event leaves every atom unchanged.

## Depends on

- [Action models](../../../../Logic/modal-logic/finite-action-models/action-model.md)
- [Path formulas](path-formulas.md)

## Proof depends on

None.

## Sources

- A. Burigana, P. Felli, M. Montali and N. Troquard, [“A Semantic Approach to Decidability in Epistemic Planning,” ECAI 2023](https://cris.unibo.it/bitstream/11585/963908/2/FAIA-372-FAIA230286.pdf), §4.1, p. 324; [extended version, Appendix B.1.2, Figure 8](https://arxiv.org/pdf/2307.15485v1#page=12) and the conventions on relations and postconditions preceding Figure 4.
