# Contexts of D<:

A context $\Gamma$ of the calculus $D_{<:}$ is a finite list of typings $x : T$, of a variable $x$, which is a natural number, by a [type](types-of-d-sub.md) $T$. The context $\Gamma; x : T$ is $\Gamma$ extended by the typing $x : T$, and $\Gamma(x)$ is the type in the most recent typing of $x$ in $\Gamma$.

Every such list is a context, with no condition of well-formedness: it may type a variable more than once, and its types may mention variables that it does not type. The source uses only well-formed contexts, in which each variable is typed at most once and its type mentions only variables typed before it.

## Sources

- [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments* (§2, contexts; §3, Fig. 3)](<https://arxiv.org/abs/1908.05294v1>).
