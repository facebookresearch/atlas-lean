# The function i_G of a quotient

Let $A \to C \to B$ be a tower of commutative rings with $B$ and $C$ discrete valuation rings, $B$ torsion-free over $C$ and $C \to B$ a local homomorphism. Let a finite group $G$ act on $B$ fixing the image of $A$, a group $Q$ act on $C$, and $\pi \colon G \to Q$ a surjective homomorphism with $\pi(s)(c) = s(c)$ in $B$ for $s \in G$ and $c \in C$, whose kernel is a Galois group of $B$ over $C$. Let $x$ generate $B$ and $y$ generate $C$ as $A$-algebras, $i_G$ and $i_Q$ the functions of [The function i_G of a finite Galois extension of local fields](../../../../RingTheory/ramification/decomposition-and-inertia-groups/the-function-i-g.md) through $x$ and $y$, and $e'$ the ramification index of $\mathfrak{m}_B$ over $C$. Then for every $\delta \in Q$,

$$e' \cdot i_Q(\delta) = \sum_{s \in G,\ \pi(s) = \delta} i_G(s)$$

in $\mathbb{N} \cup \{\infty\}$. Equivalently, since $e' \ge 1$, $i_Q(\delta) = \frac{1}{e'} \sum_{\pi(s) = \delta} i_G(s)$, the source's $i_{G/H}(\delta) = \frac{1}{e'} \sum_{s \mapsto \delta} i_G(s)$. The source evaluates the identity case separately as $\infty$; this states only the multiplied-out equality.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.3, pp. 25–26, Proposition 1.68, formula (1.38), and its proof (the minimal polynomial $f$ of $x$ over $K'$ and
  $g(X) - y = f(X)h(X)$).
