# Hi-C contact-map summaries

Standard one- and two-dimensional summaries of chromosome conformation capture contact maps: the
decay of contact probability with genomic separation and the observed-over-expected maps built on
it, compartment eigenvectors and class-averaged saddle summaries, and insulation profiles whose
minima mark domain boundaries.

Contact frequency falls steeply with genomic separation because a chromosome is a long polymer;
the slope of the contact probability $P(s)$ at a given scale reflects folding at that scale and
changes with the cell cycle and with loop-extruding complexes. Counting only valid pairs at each
separation keeps filtered bins from biasing the mean. Dividing by $P(s)$ removes the polymer trend
so that locus-specific features, notably the plaid pattern of active and inactive compartments,
dominate the matrix; the leading eigenvector of that matrix then separates the two compartment
types, but an eigenvector is defined only up to sign, hence the phasing track. In a saddle summary,
enrichment in the same-class corners relative to the opposite-class corners quantifies compartment
strength.

- [Contact-probability scaling](contact-probability-scaling.md)
- [Local slope of contact-probability scaling](local-slope-of-contact-probability.md)
- [Observed-over-expected map](observed-over-expected-map.md)
- [Phased cis compartment profile](phased-compartment-profile.md)
- [Saddle summary of a contact map](saddle-summary.md)
- [Diamond insulation score and boundary prominence](diamond-insulation-score-and-boundary-prominence.md)
