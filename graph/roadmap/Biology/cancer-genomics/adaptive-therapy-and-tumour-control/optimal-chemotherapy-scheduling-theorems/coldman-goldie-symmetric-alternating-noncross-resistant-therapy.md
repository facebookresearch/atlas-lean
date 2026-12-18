# Coldman-Goldie theorem on optimal alternation of two non-cross-resistant drugs

For a tumour in which resistance to each of two equally effective, non-cross-resistant drugs arises by mutation, the probability of cure over a fixed number of cycles is maximized by strictly alternating the drugs.

Consider a tumour of sensitive cells growing by a stochastic birth process with mutation to resistance against drug $A$ only, drug $B$ only, or both, at small rates, with $A$ and $B$ given in $2n$ treatment cycles separated by regrowth intervals. Assume the symmetric case: the two drugs have equal kill fractions on sensitive cells, equal mutation rates to resistance, and no cross-resistance.

**Theorem (Coldman–Goldie 1983).** Under the hypotheses above the cure probability (no doubly resistant cells arise and singly resistant cells are eliminated by the other drug) is an explicit function of the treatment sequence, and it is maximized by the alternating schedule:

$$
P_{\mathrm{cure}}(ABAB\cdots AB) = \max_{\text{sequences with } n \text{ cycles of each drug}} P_{\mathrm{cure}} ,
$$

because alternation minimizes the time each singly resistant subpopulation can grow before being treated by the other drug.

## Depends on

None.

## Proof depends on

- [Galton–Watson extinction criterion](../../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stochastic mutation model with singly and doubly resistant phenotypes
2. Cure probability as a function of the treatment sequence
3. Optimality of strict alternation in the symmetric case

## Sources

- [A. J. Coldman and J. H. Goldie, *A model for the resistance of tumor cells to cancer chemotherapeutic agents*, Math. Biosci. 65 (1983), 291-307](https://doi.org/10.1016/0025-5564(83)90066-4)
