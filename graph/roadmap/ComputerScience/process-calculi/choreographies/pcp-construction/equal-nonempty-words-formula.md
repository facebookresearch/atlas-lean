# The equal nonempty words formula

For word variables $\mathit{str}_1,\mathit{str}_2$ at participant $A$, the observation formula in the Post correspondence construction is

$$
\Diamond\bigl((\mathit{str}_1@A=\mathit{str}_2@A)\land(\mathit{str}_1@A\ne\varepsilon)\land(\mathit{str}_2@A\ne\varepsilon)\bigr),
$$

where $\varepsilon$ is the empty word and $\ne$ denotes negated equality. The modality $\Diamond$ asks whether a finite path of one or more transitions reaches a configuration in which the enclosed assertion holds. It tests the two stored words, not the indices that produced them.

## Depends on

- [The global logic for choreographies](../global-logic-for-choreographies.md)

## Proof depends on

None.

## Sources

- Marco Carbone, Davide Grohmann, Thomas T. Hildebrandt and Hugo A. López, [“A Logic for Choreographies”](https://doi.org/10.4204/EPTCS.69.3), *EPTCS* 69 (2011), Table 3 (p. 37) and the displayed formula $\phi$ following the initial configuration in Definition 4.2 (p. 38). [Open text](https://arxiv.org/pdf/1110.4159v1#page=10).
