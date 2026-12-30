# When a pre-matching represents a matching

Let $\nu$ be a [pre-matching](pre-matching.md) on sets $W$ of workers and $F$ of firms, assigning each agent a finite set of partners. There is a [matching](../many-to-many-matching/definitions/matching.md) with exactly these assignments if and only if

$$
\forall w\in W,\ \forall f\in F,\qquad f\in\nu(w)\ \Longleftrightarrow\ w\in\nu(f).
$$

This condition is vacuous if either side is empty.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Sections 5.1–5.2 and Definition 5.1.
