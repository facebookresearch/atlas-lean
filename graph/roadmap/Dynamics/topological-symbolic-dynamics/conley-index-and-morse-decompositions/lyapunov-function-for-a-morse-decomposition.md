# Lyapunov function for a Morse decomposition

A Morse decomposition of an isolated invariant set admits a continuous function that is constant on each Morse set and strictly decreasing along every orbit outside the Morse sets.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow, let $S$ be an isolated invariant set of $\varphi$, and let $\mathcal{M} = \{M(p) : p \in P\}$ be a Morse decomposition of $S$, as in [Morse decomposition of an isolated invariant set](morse-decomposition.md).

**Theorem (Conley).** There is a continuous function $V : S \to [0,1]$ such that

1. for each $p \in P$, $V$ is constant on $M(p)$: $V(x) = V(y)$ for all $x, y \in M(p)$; and
2. $V(\varphi(t,x)) < V(x)$ for every $x \in S \setminus \bigcup_{p \in P} M(p)$ and every $t > 0$.

The case of a two-member decomposition $\{A, R\}$ coming from an attractor–repeller pair is the [attractor–repeller decomposition theorem](attractor-repeller-decomposition.md), where moreover $V = 0$ on $A$ and $V = 1$ on $R$.

## Depends on

- [Morse decomposition of an isolated invariant set](morse-decomposition.md)

## Proof depends on

- [Attractor–repeller decomposition and its Lyapunov function](attractor-repeller-decomposition.md)

## Sources

- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §3, p. 13, Theorem 6 (the source says the proof extends the argument for attractor–repeller pairs), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
