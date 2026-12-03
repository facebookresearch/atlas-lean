# A continuous monotone map solves the strong variational inequality

For real reflexive Banach E, a norm-continuous monotone A:E→E*, and a nonempty bounded closed convex K⊂E, there is u∈K with ⟨Au,w-u⟩≥0 for every w∈K.

## Proof sketch

Use the existing weak Minty inequality to choose u with ⟨Av,u-v⟩≤0 for v∈K. For a fixed w∈K put v_t=u+t(w-u), 0<t≤1. Convexity puts v_t in K. Dividing the inequality by t yields ⟨Av_t,w-u⟩≥0; norm continuity at u lets t decrease to0 and gives the claimed inequality.

## Depends on

- [Monotone maps into a dual space](../../../banach-spaces/monotone-operators-and-variational-inequalities/monotone-map.md)

## Proof depends on

- [Weak variational inequality for a monotone map](../../../banach-spaces/monotone-operators-and-variational-inequalities/minty-weak-variational-inequality.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Problem31(B1), including its stated line-segment hint, printed p.484.
