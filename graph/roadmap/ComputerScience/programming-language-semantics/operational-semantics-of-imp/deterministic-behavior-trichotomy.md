# Deterministic behaviour trichotomy

In a deterministic operational semantics, every
configuration has exactly one of three behaviours: finite reduction (in zero or more steps) to
exactly one final configuration, finite reduction to a stuck configuration (a terminal
configuration that is not final), or divergence along an infinite transition sequence
(configurations may repeat). Determinism means that the underlying unlabelled transition relation
has at most one successor, regardless of labels. Final configurations have no outgoing
transitions. No finiteness, decidability, totality or nonempty-final-set assumption is required.

## Sources

- G. D. Plotkin, *A structural approach to operational semantics*, Journal of Logic and Algebraic Programming 60–61 (2004), 17–139, §1.2, Definitions 1–2, and §1.3, Note 3 and Definition 6: https://homepages.inf.ed.ac.uk/gdp/publications/sos_jlap.pdf. The cited passages give the transition-system definitions and determinism condition; they do not prove the exhaustive, pairwise-exclusive trichotomy stated here.
