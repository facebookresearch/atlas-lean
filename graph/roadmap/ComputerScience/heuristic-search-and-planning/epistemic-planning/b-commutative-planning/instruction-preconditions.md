# Designated-event preconditions for counter instructions

Let $M=(I_0,\ldots,I_T)$ be a [two-counter program](two-counter-run.md) and $(k,l,m)$ a configuration with $k<T$. In the instruction action $a_M(k,l,m)$ of Burigana, Felli, Montali and Troquard, there is one designated event. Its precondition is specified by the instruction and, for a conditional instruction, by the contents of the tested counter.

Write $\phi_k=\Diamond_0\mu_k(p_1)$ and $Z_i=\Diamond_0\mu_0(p_{i+2})$ for $i=0,1$, using the [path formulas](path-formulas.md). Counter $0$ has value $l$ and label $p_2$; counter $1$ has value $m$ and label $p_3$.

- For either increment or an unconditional jump, the precondition is $\phi_k$.
- For a zero-test with decrement on counter $i$, the action chosen for counter value zero has precondition $\phi_k\land Z_i$. The action chosen for a positive value has precondition $\phi_k\land\neg Z_i$.

## Depends on

- [The run of a two-counter program from zero](two-counter-run.md)
- [Path formulas](path-formulas.md)
- [Pointed action models and their preconditions](../../../../Logic/modal-logic/finite-action-models/action-model.md)

## Proof depends on

None.

## Sources

- A. Burigana, P. Felli, M. Montali and N. Troquard, [“A Semantic Approach to Decidability in Epistemic Planning,” ECAI 2023](https://cris.unibo.it/bitstream/11585/963908/2/FAIA-372-FAIA230286.pdf), §4.1, p. 324; [extended version, Appendix B.1.2](https://arxiv.org/pdf/2307.15485v1#page=13), Figures 10–13 (designated events) and the case split for Lemma B.6(1).
