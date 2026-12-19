# Tile rules for a Turing machine computation

Let a nondeterministic Turing machine have a finite tape alphabet $\Sigma$ with a designated blank, a finite state set $Q$ with start state $q_0$ and accepting state $q_A$, and a transition relation $\delta$. A move $(a,q)\to(b,p,D)$ in $\delta$ reads $a$ in state $q$, writes $b$, enters state $p$ and moves one cell in direction $D\in\{L,R\}$ (left or right). The tape has a leftmost cell and extends indefinitely to the right.

Here $a,b\in\Sigma$ and $q,p\in Q$. The interior tiles have three forms:

- A plain tile $[a]$ records just a tape symbol.
- A head tile $[a,q,d]$, with $d\in\{l,r\}$, records the current head position and state. The lower-case letter indicates arrival from the left or right, respectively, with $l$ also used at the initial position.
- A departure tile $[a,q,D]$, with $D\in\{L,R\}$, records the symbol just written, the new state and the direction taken from this cell.

A row consists of a west marker, a nonempty finite sequence of interior tiles and an east marker. Its horizontal rules are as follows, with symbols and states unrestricted unless specified:

- After the west marker one may put $[a]$, $[a,q,r]$, $[a,q,R]$ or $[a,q_0,l]$.
- After $[a]$ one may put $[b]$, $[b,p,r]$, $[b,p,R]$ or the east marker.
- After $[a,q,r]$ one must put $[b,q,L]$; after $[a,q,R]$ one must put $[b,q,l]$.
- After $[a,q,l]$ or $[a,q,L]$ one may put only $[b]$ or the east marker.

Time runs upwards. Two rows of the same width obey the vertical rules if, in each interior column:

- above a head tile $[a,q,d]$ there is a departure tile $[b,p,D]$ with $(a,q)\to(b,p,D)$ in $\delta$;
- above a plain tile $[a]$ or a departure tile $[a,q,D]$ there is $[a]$, $[a,p,r]$ or $[a,p,l]$, with $p\ne q_0$ required in the last case only.

These are the simulation rules before imposing the extra conditions for the two layers of the square tiling construction.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Gottesman and S. Irani, [The Quantum and Classical Complexity of Translationally-Invariant Tiling and Hamiltonian Problems](https://theoryofcomputing.org/articles/v009a002/v009a002.pdf), *Theory of Computing* 9(2) (2013), §3, pp. 43-46, especially Table 3 and the description of the three tile types on p. 45. The rows here have at least one tape cell; the starred west-marker entry is used before the modifications in Table 4.
