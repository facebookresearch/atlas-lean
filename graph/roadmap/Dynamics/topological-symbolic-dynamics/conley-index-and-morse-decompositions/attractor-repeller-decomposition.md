# Attractor–repeller decomposition and its Lyapunov function

Every point of an isolated invariant set lies in the attractor, in the dual repeller, or on an orbit running from the repeller to the attractor, and a continuous function on the set decreases strictly along those connecting orbits.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow, let $S$ be an isolated invariant set of $\varphi$, and let $(A,R)$ be an attractor–repeller pair decomposition of $S$, with $\omega$, $\alpha$ the omega- and alpha-limit sets, all as in [Attractor–repeller pair of an isolated invariant set](attractor-repeller-pair.md). Put

$$C(R,A) = \{x \in S : \omega(x) \subseteq A \text{ and } \alpha(x) \subseteq R\},$$

the set of connecting orbits from $R$ to $A$.

**Theorem (Conley).**

1. $S = A \cup R \cup C(R,A)$.
2. There is a continuous function $V : S \to [0,1]$ such that $V^{-1}(1) = R$, $V^{-1}(0) = A$, and $V(\varphi(t,x)) < V(x)$ for every $x \in C(R,A)$ and every $t > 0$.

Part 1 says that all recurrent dynamics of $S$ takes place in $A \cup R$; part 2 says that off $A \cup R$ the flow is gradient-like. The analogous statement for a continuous map of a compact metric space is [Lyapunov function for an attractor of a continuous map](lyapunov-function-for-an-attractor-of-a-map.md).

## Depends on

- [Attractor–repeller pair of an isolated invariant set](attractor-repeller-pair.md)

## Proof depends on

None.

## Sources

- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §3, p. 12, Theorem 4 (the source credits a proof to D. Salamon, Trans. AMS 291 (1985)), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
