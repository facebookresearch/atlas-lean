# Interval narrowing precludes an infinite strict descent

The standard narrowing $\Delta$ on nested integer intervals is a narrowing on ordered pairs of bounds. In detail, for integer intervals $J\subseteq I$,

$$
J\subseteq I\mathbin{\Delta}J\subseteq I.
$$

If $(I_n)_{n\ge 0}$ and $(J_n)_{n\ge 0}$ are sequences of integer intervals with $J_n\subseteq I_n$ and $I_{n+1}=I_n\mathbin{\Delta}J_n$ for all $n\ge 0$, then $I_{n+1}=I_n$ for some $n\ge 0$. The empty interval is allowed throughout.

## Depends on

- [Interval abstract domain and Galois insertion](../../abstract-interpretation/numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md)
- [Narrowing on ordered pairs of bounds](narrowing-on-ordered-pairs.md)
- [Narrowing on nested integer intervals](interval-narrowing.md)

## Proof depends on

No additional prerequisites.

## Sources

- P. Cousot and R. Cousot, [*Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-POPL-77-ACM-p238--252-1977.pdf), POPL 1977, §9.3.4, conditions 9.3.4.2–3, and §9.4, pp. 248–249, for interpolation and exclusion of strict descent at every step, here on nested arguments.
- G. Amato, S. Di Nardo Di Maio, M. C. Meo and F. Scozzari, [*Descending chains and narrowing on template abstract domains*](https://www.sci.unich.it/~amato/papers/actainf16.pdf), Acta Informatica 55 (2018), §1, pp. 4–5 of the accepted manuscript, for the standard narrowing with this argument restriction and the empty interval case.
