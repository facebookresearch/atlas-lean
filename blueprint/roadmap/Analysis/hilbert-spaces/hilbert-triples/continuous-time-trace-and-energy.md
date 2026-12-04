# Continuous Hilbert traces and the energy identity

For a real Gelfand triple and T>0, every u∈L2(0,T;V) with u′∈L2(0,T;V*) has a unique H-continuous representative on[0,T], and ||u(t)||H²−||u(s)||H²=2 integral_s^t ⟨u′,u⟩_(V*,V) for0≤s≤t≤T.

## Proof sketch

For smooth w choose a time s where ||w(s)||H² is no larger than its time average. If c is the V→H embedding bound, the smooth energy identity and Cauchy–Schwarz give sup_t||w(t)||H²≤(c²/T)||w||L2V²+2||w′||L2V*||w||L2V. Apply this to differences of the smooth-time approximants: they are Cauchy uniformly in H and define the continuous representative. Their dual products converge in L1, so the integrated energy identity passes to all s,t. Integration by parts against a fixed v∈V follows by the same limit. Uniqueness follows from continuity and equality almost everywhere.

## Depends on

- [A real Gelfand Hilbert triple](gelfand-hilbert-triple.md)

## Proof depends on

- [Smooth approximation in the Hilbert-triple energy space](smooth-time-density.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Theorem10.9 Hilbert-triple framework and its H-continuous solution conclusion; Theorem4.22 regularization.
