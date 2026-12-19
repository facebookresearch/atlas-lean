# The gradual guarantee with injections and projections

Here the only casts inject a ground type into the unknown type or project back to a ground type. The guarantee compares outcomes, including divergence, without comparing the values returned. In contrast, [The gradual guarantee for the GTLC](../gtlc-gradual-guarantee.md) concerns a translation with labelled casts between function types and compares the resulting values by precision.

- [The cast calculus with injections and projections](calculus.md)
- [Precision in the injection and projection calculus](precision.md)
- [Gradual behaviour of two terms](gradual-behaviour.md)
- [The gradual guarantee for closed cast terms](closed-term-guarantee.md)

## Sources

- J. G. Siek, [*Gradual Guarantee via Step-Indexed Logical Relations in Agda*](https://arxiv.org/pdf/2412.03125v1), EPTCS 413 (2024), pp. 27–42, doi:10.4204/EPTCS.413.3 (published version, read in the EPTCS copy on arXiv), §§2–3 and 7, pp. 28–32 and 40–41 (casts and observations).
- J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, [*Refined Criteria for Gradual Typing*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol032-snapl2015/LIPIcs.SNAPL.2015.274/LIPIcs.SNAPL.2015.274.pdf), SNAPL 2015, Fig. 4 and Theorem 5, pp. 281 and 284 (GTLC formulation).
