# Viterbi recursion of the decoding model

The Viterbi variables of the decoding model of
$G$, $\ell$ and $\pi$ satisfy
$\delta_{i+1}(s) = \bigl(\max_{s'} \delta_i(s') \, [s' \to s \text{ allowed}]\bigr) \,
\pi_{i+1}(\ell(s))$: transition weights are replaced by $0/1$ admissibility indicators and
emissions by the label weights.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding".
