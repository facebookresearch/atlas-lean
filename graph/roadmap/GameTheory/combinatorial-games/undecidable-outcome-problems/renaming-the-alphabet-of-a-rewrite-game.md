# Renaming the alphabet of a rewrite game

Let $G$ be a [rewrite game](rewrite-games.md) over a finite alphabet $A$ with rules $R$, and let $\varphi\colon A\to B$ be a bijection onto a finite alphabet $B$, extended letter by letter to a bijection $\varphi\colon A^*\to B^*$ with $\varphi(xy)=\varphi(x)\varphi(y)$. Let $\varphi(G)$ be the list of the rules $\varphi(u)\to\varphi(v)$ for $u\to v$ in $R$.

1. For all words $w,w'$ over $A$, $w$ rewrites to $w'$ in one step of $G$ if and only if $\varphi(w)$ rewrites to $\varphi(w')$ in one step of $\varphi(G)$, and every one-step rewrite of $\varphi(w)$ is of this form. So $\varphi(G)$ is a rewrite game over $B$.
2. $\varphi(G)$ is [strongly terminating](strongly-terminating.md) if and only if $G$ is.
3. A word $w$ is a [P-position](is-p.md) of $G$ if and only if $\varphi(w)$ is a P-position of $\varphi(G)$, and likewise for [N-positions](is-n.md).
4. A language $L\subseteq A^*$ is [star-free](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md) over $A$ if and only if $\varphi(L)$ is star-free over $B$.
5. If a deterministic automaton with finitely many states over $A$ accepts $L$, the automaton with the same states, the same initial and accepting states, and the transition of each letter $a$ given to $\varphi(a)$ is a deterministic automaton over $B$ that accepts $\varphi(L)$; and, as for every renaming of letters by a bijection, $L$ is [regular](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md) if and only if $\varphi(L)$ is.

## Depends on

- [Rewrite games](rewrite-games.md)
- [Strongly Terminating](strongly-terminating.md)
- [Is P](is-p.md) and [Is N](is-n.md)
- [Star-free languages](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md)
- [Regular languages](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

- [Is P iff](is-p-iff.md), for the recursive description of the P-positions
- [Renaming letters by a bijection preserves and reflects regularity](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/inverse-homomorphic-images-of-regular-languages/is-regular-alphabet-preimage-equiv-iff.md), for the regularity in item 5, applied to the inverse renaming

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5, §5, for rewrite games and their positions, as background. The statement in this form and its proof are derived here.
