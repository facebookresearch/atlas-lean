# The guarded public branch has exactly one completion time

Let $\mathcal{A}$ be a parametric timed automaton with initial location $s$, designated location $q$, and a clock $x$ that starts at zero and is never reset. Add four fresh, pairwise distinct locations $i,b,p,f$, with $i$ the new initial location, $p$ private, and $f$ final. All four fresh locations have the identically true invariant. Locations $i,p,f$ are urgent, meaning that no positive delay is allowed there, and $b$ is nonurgent, so arbitrary nonnegative delay is allowed at $b$. Add exactly the edges $i\to s$, $i\to b$, $q\to p$, $p\to f$, and $b\to f$, all without resets. Guard $b\to f$ by $x=1$ and leave the other new edges unguarded. For every parameter valuation, the set of elapsed times from the start at $i$ to entry into $f$ along finite runs that never visit $p$ is $\{1\}$.

## Depends on

- [Timed opacity of parametric timed automata](timed-opacity-of-parametric-timed-automata.md)

## Proof depends on

None.

## Sources

- Étienne André, Didier Lime, Dylan Marinho, and Jun Sun, "Guaranteeing timed opacity using parametric timed model checking", ACM Transactions on Software Engineering and Methodology 31(4) (2022), doi:10.1145/3502851, arXiv:2206.05438v1, Section 7.1, proof of Theorem 3 and Figure 9, pp. 22–23.
