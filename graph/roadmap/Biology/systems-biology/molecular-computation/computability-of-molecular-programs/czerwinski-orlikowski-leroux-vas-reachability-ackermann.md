# Czerwinski-Orlikowski and Leroux theorem: reachability for vector addition systems (stochastic CRN state spaces) is Ackermann-complete

Reachability in vector addition systems, equivalently Petri nets and the discrete state spaces of chemical reaction networks, is Ackermann-hard and hence not primitive recursive; with the known Ackermannian upper bound it is Ackermann-complete.

A $d$-dimensional vector addition system is a finite set $A\subset\mathbb Z^d$; a configuration $v\in\mathbb N^d$ steps to $v+a$ for $a\in A$ whenever $v+a\in\mathbb N^d$. The reachability problem asks, given $d$, $A$ and $s,t\in\mathbb N^d$ in binary, whether $t$ is reachable from $s$. A chemical reaction network with reactions $r\to p$ on configurations in $\mathbb N^{\Lambda}$ is the vector addition system with additional enabledness condition $c\ge r$, and its reachability problem is interreducible with that of vector addition systems.

**Theorem (Czerwinski and Orlikowski, 2021; Leroux, 2021).** Under the hypotheses above, the reachability problem for vector addition systems is hard for the complexity class $\mathbf{ACKERMANN}$ under elementary reductions; in particular it is not primitive recursive, and together with the Ackermannian upper bound it is $\mathbf{ACKERMANN}$-complete:

$$
\mathrm{VAS\text{-}REACH}\ \text{is}\ \mathbf{ACKERMANN}\text{-complete},\qquad \mathrm{VAS\text{-}REACH}\notin\mathbf{PR}.
$$

Both lower-bound proofs simulate counter programs whose counters are bounded by Ackermann-fast growing functions, using amplifier gadgets that compute large values exactly; the two papers obtained the bound independently. Decidability itself is the earlier theorem of Mayr and Kosaraju.

## Depends on

- [Vector addition systems](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/vector-addition-systems.md)

## Proof depends on

- [Simulation of single-tape Turing machines by three-counter and four-counter machines](../../../../TheoryOfComputation/turing-machines/universal-machines/tag-and-counter-universality/minsky-four-counter-tm-simulation.md)
- [Reachability in Petri nets is decidable](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/reachability-is-decidable.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Vector addition systems, Petri nets and chemical reaction networks; equivalence of their reachability problems.
2. The fast-growing hierarchy and the class ACKERMANN.
3. Counter programs with Ackermann-bounded counters and their simulation by vector addition systems (amplifiers and zero tests by exact computation).
4. Combination with the Ackermannian upper bound to obtain completeness.

## Sources

- [W. Czerwinski and L. Orlikowski, *Reachability in vector addition systems is Ackermann-complete*, Proceedings of the 62nd IEEE Symposium on Foundations of Computer Science (2021), 1229-1240.](https://doi.org/10.1109/FOCS52979.2021.00120)
- [J. Leroux, *The reachability problem for Petri nets is not primitive recursive*, Proceedings of the 62nd IEEE Symposium on Foundations of Computer Science (2021), 1241-1252.](https://doi.org/10.1109/FOCS52979.2021.00121)
