# Compositional substitutivity of I/O automaton traces

A sequence of external actions is a trace of a strongly compatible countable parallel composition of I/O automata if and only if its projection to each component's external signature is a trace of that component, making trace inclusion a precongruence for parallel composition.

Let $\{A_i\}_{i \in I}$ be a strongly compatible countable family of [I/O automata](io-automata-and-compatibility.md) and let $A = \prod_{i \in I} A_i$ be their parallel composition. For any finite or infinite sequence $\beta$ of actions in $\mathrm{ext}(A)$ and any $i \in I$, write $\beta|_{\mathrm{ext}(A_i)}$ for the subsequence obtained by deleting all actions outside $\mathrm{ext}(A_i)$. Let $\mathrm{traces}(A)$ denote the set of all finite and infinite traces of $A$ (deleting internal actions as in [Execution traces](../forward-and-backward-simulations/execution-traces.md)). Extending binary finite-behaviour [projection](../../../process-calculi/input-output-automata/beh-proj-left.md) and [pasting](../../../process-calculi/input-output-automata/beh-of-proj.md) to countable compositions and infinite or fair executions:

1. **Trace projection and pasting.** For every sequence $\beta$ over $\mathrm{ext}(A)$,

$$
\beta \in \mathrm{traces}\Bigl(\prod_{i \in I} A_i\Bigr) \iff \forall i \in I,\; \beta|_{\mathrm{ext}(A_i)} \in \mathrm{traces}(A_i).
$$

The same characterization holds for finite traces $\mathrm{traces}^*(A)$ and for fair traces $\mathrm{fairtraces}(A)$.

2. **Compositional substitutivity (precongruence).** Let $\{B_i\}_{i \in I}$ be a second strongly compatible family of I/O automata with matching external signatures ($\mathrm{in}(A_i) = \mathrm{in}(B_i)$ and $\mathrm{out}(A_i) = \mathrm{out}(B_i)$ for every $i \in I$). If $\mathrm{traces}(A_i) \subseteq \mathrm{traces}(B_i)$ for every $i \in I$, then

$$
\mathrm{traces}\Bigl(\prod_{i \in I} A_i\Bigr) \subseteq \mathrm{traces}\Bigl(\prod_{i \in I} B_i\Bigr)
$$

(and likewise for finite traces and fair traces).

Input-enabledness is not needed for the trace-projection equivalence itself, but ensures that no component can block another component's output action, enabling compositional refinement of open systems.

## Depends on

- [Input/output automata, strong compatibility, and parallel composition](io-automata-and-compatibility.md)
- [Execution traces](../forward-and-backward-simulations/execution-traces.md)
- [Finite trace inclusion](../forward-and-backward-simulations/finite-trace-inclusion.md)
- [Automata and trace inclusion](../forward-and-backward-simulations/automata-and-trace-inclusion.md)

## Proof depends on

- [Input/output automata, strong compatibility, and parallel composition](io-automata-and-compatibility.md)
- [Projection of a behaviour of a composition onto its first component](../../../process-calculi/input-output-automata/beh-proj-left.md)
- [Projection of a behaviour of a composition onto its second component](../../../process-calculi/input-output-automata/beh-proj-right.md)
- [Pasting behaviours of the components of a composition](../../../process-calculi/input-output-automata/beh-of-proj.md)

## Sources

- N. A. Lynch and M. R. Tuttle, ["An introduction to input/output automata"](https://groups.csail.mit.edu/tds/papers/Lynch/CWI89.pdf), *CWI Quarterly* 2(3):219–246, 1989, Section 3
- N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Sections 8.2–8.3
