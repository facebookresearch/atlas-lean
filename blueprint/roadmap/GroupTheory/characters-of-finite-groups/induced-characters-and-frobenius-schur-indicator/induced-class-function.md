# Induced class function

Let $G$ be a finite group, $H$ a subgroup and $k$ an algebraically closed field of characteristic $0$ (for example $\mathbb{C}$), and let $\psi\colon H \to k$ be a class function on $H$. Choose representatives $x_\sigma$ of the right cosets $\sigma = Hx_\sigma$ of $H$ in $G$. The *induced class function* $\operatorname{Ind}_H^G \psi\colon G \to k$ is

$$
(\operatorname{Ind}_H^G \psi)(g) = \sum_{\sigma \in H \backslash G,\ x_\sigma g x_\sigma^{-1} \in H} \psi(x_\sigma g x_\sigma^{-1}).
$$

Replacing $x_\sigma$ by $h x_\sigma$, with $h\in H$, conjugates $x_\sigma g x_\sigma^{-1}$ by $h$, so the value is independent of the representatives. Reindexing the right cosets by $Hx\mapsto Hxt$ shows that the value at $tgt^{-1}$ equals the value at $g$; thus it is a class function on $G$.

Since $k$ has characteristic $0$, counting the $|H|$ representatives in each right coset gives

$$
(\operatorname{Ind}_H^G \psi)(g) = \frac{1}{|H|} \sum_{x \in G,\ x g x^{-1} \in H} \psi(x g x^{-1}).
$$

## Expansion

Statement prerequisites:

- [Class functions on a group](../irreducible-characters-and-class-functions/is-class-function.md), for class functions on $H$ and on $G$

Proof prerequisites:

- [Class functions on a group](../irreducible-characters-and-class-functions/is-class-function.md), for independence of the representatives and the averaged formula

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, version of January 10, 2011, <https://math.mit.edu/~etingof/replect.pdf>, Theorem 4.32 and the Remark after it, p. 55 (stated there for $\psi = \chi_V$ over a field $k$, with the invertibility condition for the averaged formula).
- V. Serganova, *Representation theory*, lecture notes, week 4 (September 27, 2005), <https://math.berkeley.edu/~serganov/math252/notes4.pdf>, Lemma 2.2 and the definition of $\mathrm{Ind}_H^G$ on class functions after Theorem 2.4 (with left coset representatives $s = x_\sigma^{-1}$), under the standing assumption of week 2, <https://math.berkeley.edu/~serganov/math252/notes2.pdf>, p. 2, that $k$ is algebraically closed of characteristic $0$.
