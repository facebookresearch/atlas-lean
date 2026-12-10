# Max-flow bounds on good flow over all decompositions (OR-Quant)

In a finite DAG
with distinct source `s` and sink `t`, nonnegative real arc loads `f`, and conservation
away from the terminals, the attainable good-flow values form the closed interval
`[U - maximumAvoidingFlow, maximumFirstHitFlow]`, where `U` is the net outflow of `f` at `s`
(the total flow, since no arc enters `s`), with both endpoints attained.
The source/sink convention is explicit: no arc enters `s` and no arc leaves `t`.
A strictly increasing natural-number rank expresses acyclicity. Existing walk
and traversal-volume definitions therefore describe paths and edge-membership loads;
`markedPathWeight` counts each good path's coefficient once, even with several marked arcs.

The reduction is also specified on duplicate-free vertex and arc listings, with a stored
marking bit per input arc. Its unit-cost real RAM oracle program constructs both auxiliary
networks in at most `3 |V| + 4 |E| + 4` local steps (including final subtraction), and makes
exactly two maximum-flow queries. An oracle must return the existing mathematical maximum
flow of the network it receives; no correctness or complexity conclusion is assumed.
Thus the remaining running time is that of these two maximum-flow computations.

For transcript quantification, this interval is the range of total abundance of transcripts
using at least one selected splice junction, among decompositions explaining the same flow.

## Sources

- H. Zheng, C. Ma and C. Kingsford, *Deriving ranges of optimal estimated transcript expression due to nonidentifiability*, Journal of Computational Biology 29(2):121–139 (2022), §2.4.1, Definitions 2–6, Lemma 2 and Theorems 1, 3 (Diff-Flow), 4 (Split-Flow), <https://doi.org/10.1089/cmb.2021.0444>.
