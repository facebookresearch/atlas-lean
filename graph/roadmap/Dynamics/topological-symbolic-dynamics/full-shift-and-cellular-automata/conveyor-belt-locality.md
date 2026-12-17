# A cellular automaton’s radius bounds its action on a conveyor belt

Let $A$ be a nonempty finite alphabet and let $f$ be a cellular automaton on $A^{\mathbb Z}$ with a nonnegative integer radius $r$: the output at any integer site $j$ depends only on the input at sites $j-r$ through $j+r$. For each integer $k\ge 1$, let $f_k$ be its action on length-$k$ conveyor belts. For any two such belts $w,w'$ and any index $0\le i<k$, if $w$ and $w'$ agree at all integer indices from $\max(0,i-r)$ to $\min(k-1,i+r)$ inclusive, then $(f_k(w))_i=(f_k(w'))_i$.

## Depends on

- [Full shift space](full-shift-space.md)
- [One-dimensional cellular automaton](is-one-dimensional-ca.md)
- [The action of a cellular automaton on a conveyor belt](conveyor-belt-action.md)

## Proof depends on

None.

## Sources

- V. Salo, "A note on subgroups of automorphism groups of full shifts", Ergodic Theory and Dynamical Systems 38 (2018), 1588–1600, doi:10.1017/etds.2016.95; arXiv:1507.00820v1, Section 4, Lemma 6, p. 5 (locality clause).
