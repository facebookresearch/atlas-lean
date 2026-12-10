# Topology score

For label weights $\pi$, a predicate `isMem` marking the membrane
labels and a list of labels $y$, the topology score is the minimum of the segment scores over
the segments of $y$ that carry a membrane label, start at position $0$ (the N-terminal
segment) or end at position $|y|$ (the C-terminal segment), computed as a fold of `min` with
initial value $1$.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores" (the minimum segment score over all predicted membrane segments and the N-terminal and C-terminal segments).
