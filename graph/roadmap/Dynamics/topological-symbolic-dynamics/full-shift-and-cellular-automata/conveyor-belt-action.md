# The conveyor-belt action is faithful and uniformly local

Let $A$ be a nonempty finite alphabet. Write $\mathrm{End}(A^{\mathbb Z})$ for the monoid of cellular automata on its full shift, with composition as multiplication and the identity map as unit. For $k\ge 1$, put $W_k=(A^2)^k$. Given $w=((u_j,v_j))_{j=0}^{k-1}\in W_k$, let $x\in A^{\mathbb Z}$ be the periodic repetition of the block $u_0\cdots u_{k-1}v_{k-1}\cdots v_0$, starting at coordinate $0$. For $f\in\mathrm{End}(A^{\mathbb Z})$ define $f_k:W_k\to W_k$ by $(f_k(w))_i=(f(x)_i,f(x)_{2k-1-i})$ for $0\le i<k$. The assignment $f\mapsto(f_k)_{k\ge1}$ is an injective monoid homomorphism into $\prod_{k\ge1}\mathrm{Map}(W_k,W_k)$, where each factor is the monoid of all self-maps under composition. Moreover, suppose $r$ is a nonnegative integer and there is a local rule $F\colon A^{2r+1}\to A$ such that $f(y)_n=F(y_{n-r},\ldots,y_{n+r})$ for every $y\in A^{\mathbb Z}$ and $n\in\mathbb Z$. Then for every $k\ge1$, every $0\le i<k$, and all $w,w'\in W_k$, if $w$ and $w'$ agree at all indices from $\max(0,i-r)$ through $\min(k-1,i+r)$, then $f_k(w)$ and $f_k(w')$ agree at index $i$.

## Depends on

- [Full shift space](full-shift-space.md)
- [One-dimensional cellular automaton](is-one-dimensional-ca.md)

## Proof depends on

None.

## Sources

- V. Salo, "A note on subgroups of automorphism groups of full shifts", Ergodic Theory and Dynamical Systems 38 (2018), 1588–1600, doi:10.1017/etds.2016.95; arXiv:1507.00820v1, Section 4, Definition 1 and Lemma 6, p. 5.
