# Morse decomposition of an isolated invariant set

A Morse decomposition splits an isolated invariant set into finitely many disjoint compact invariant pieces that carry all of its recurrent behavior, ordered so that every other orbit runs downhill from one piece to a lower one.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow and let $S$ be an isolated invariant set of $\varphi$, with omega- and alpha-limit sets $\omega(x)$, $\alpha(x)$ as in [Attractor–repeller pair of an isolated invariant set](attractor-repeller-pair.md).

Let $P$ be a finite set and let $\mathcal{M} = \{M(p) : p \in P\}$ be a family of pairwise disjoint compact invariant subsets of $S$ (empty members allowed). A strict partial order $<$ on $P$ is *admissible* for $\mathcal{M}$ if for every

$$x \in S \setminus \bigcup_{p \in P} M(p)$$

there are $p, q \in P$ with $q < p$, $\alpha(x) \subseteq M(p)$ and $\omega(x) \subseteq M(q)$. The family $\mathcal{M}$ is a *Morse decomposition* of $S$ if it has an admissible order; $\mathcal{M}$ together with a chosen admissible order is an *ordered Morse decomposition*, and its members are its *Morse sets*. A subset of $S$ that is a member of some Morse decomposition of $S$ is called a *Morse set* of $S$.

Every Morse decomposition has a smallest admissible order, the *flow-defined order*: the transitive closure of the relation $q \prec p$ meaning that some $x \in S \setminus \bigcup_r M(r)$ has $\alpha(x) \subseteq M(p)$ and $\omega(x) \subseteq M(q)$.

The degenerate cases are included: the one-member family $\{S\}$ is a Morse decomposition of $S$ (no point lies outside it), and if $(A,R)$ is an attractor–repeller pair decomposition of $S$, then $M(0) = A$ and $M(1) = R$, with $P = \{0,1\}$ ordered by $0 < 1$, form an ordered Morse decomposition, by the [attractor–repeller decomposition theorem](attractor-repeller-decomposition.md).

## Depends on

- [Attractor–repeller pair of an isolated invariant set](attractor-repeller-pair.md)

## Proof depends on

None.

## Sources

- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §1, pp. 229–230 (definition of a Morse decomposition and an ordered Morse decomposition, Morse sets, the order induced by the flow as the smallest admissible order) and p. 231 (an attractor–repeller pair as the simplest Morse decomposition), <https://doi.org/10.1017/S0143385700009445>.
- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §3, p. 13 (Morse decomposition of an isolated invariant set, admissible order, flow-defined order), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
