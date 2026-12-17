# The action of a cellular automaton on a conveyor belt

Let $A$ be a nonempty finite alphabet and $k\ge 1$ an integer. A length-$k$ conveyor belt over $A$ is a word $w=((u_i,v_i))_{i=0}^{k-1}$ over $A\times A$. Given a cellular automaton $f$ on the full shift $A^{\mathbb Z}$, form the word $uv^{\mathrm{rev}}$ by appending the reversal of $v$ to $u$. Let $x$ be its bi-infinite repetition, aligned so that $x_j$ is the symbol of $uv^{\mathrm{rev}}$ at the least nonnegative residue of $j$ modulo $2k$, with word indices starting at zero. Writing $y=f(x)$, define the output belt $f_k(w)$ at each index $0\le i<k$ by $(f_k(w))_i=(y_i,y_{2k-1-i})$.

## Depends on

- [Full shift space](full-shift-space.md)
- [One-dimensional cellular automaton](is-one-dimensional-ca.md)

## Proof depends on

None.

## Sources

- V. Salo, "A note on subgroups of automorphism groups of full shifts", Ergodic Theory and Dynamical Systems 38 (2018), 1588–1600, doi:10.1017/etds.2016.95; arXiv:1507.00820v1, Section 4, Definition 1, p. 5.
