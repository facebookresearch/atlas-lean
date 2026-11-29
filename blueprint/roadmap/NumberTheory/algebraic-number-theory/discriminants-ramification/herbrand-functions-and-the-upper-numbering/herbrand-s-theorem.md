# Herbrand's theorem

Let $A \to C \to B$ be a tower of commutative rings with $B$ and $C$ discrete valuation rings, with maximal ideals $\mathfrak{m}_B$ and $\mathfrak{m}_C$, $B$ a finite flat torsion-free $C$-module with separable residue field extension and $C \to B$ a local homomorphism. Let a finite group $G$ act on $B$ fixing the image of $A$, a group $Q$ act on $C$ fixing the image of $A$, and $\pi \colon G \to Q$ a surjective homomorphism with $\pi(s)(c) = s(c)$ in $B$ for $s \in G$ and $c \in C$, whose kernel is a Galois group of $B$ over $C$. Let $x$ generate $B$ and $y$ generate $C$ as $A$-algebras. Then for every real $u$, the image under $\pi$ of the lower ramification group $G_u$ (the ramification group of $G$ at $\mathfrak{m}_B$ of index $\lceil u \rceil$) is $Q_v$, the ramification group of $Q$ at $\mathfrak{m}_C$ of index $\lceil v \rceil$, where

$$v = \varphi_{L/K'}(u)$$

and $\varphi_{L/K'}$ is the Herbrand function of $\ker \pi$ acting on $B$, as on [The Herbrand function of a finite Galois extension of local fields](../../../../RingTheory/ramification/decomposition-and-inertia-groups/the-herbrand-function.md). The source states this for $u \ge -1$; for $u < -1$ both sides are the whole group.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.3, p. 27, Theorem 1.71 (Herbrand) and its proof, with formula (1.42).
