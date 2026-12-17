# Threshold graph

A simple graph has a threshold representation if its vertices can be
assigned real weights and a real cutoff such that two distinct vertices are adjacent exactly
when their weights sum to more than the cutoff. On finite labelled graphs this is equivalent
to the Chvátal–Hammer (1977) clique-weight definition `ThresholdNumber.IsThresholdGraph` by
`MetaMathlibExt.Complexity.NPComplete.ThresholdNumber.isThresholdGraph_iff`.

## Sources

- P. Diaconis, S. Holmes and S. Janson, *Threshold graph limits and random threshold graphs*, [§1, (1.1), p. 1](https://arxiv.org/pdf/0908.2448v1#page=1), for the pairwise definition.
- M. C. Francis, A. Majumder and R. Mathew, *Bounding threshold dimension*, [§1, “Threshold graphs,” p. 2](https://arxiv.org/pdf/2202.12325v1#page=2), for the clique-weight definition.
