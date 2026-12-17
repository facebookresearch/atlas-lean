# Resetting the halting state turns halting into periodicity

Let $Q$ be a finite state set with distinct initial and halting states $q_0,q_h$, and let $A$ be a finite alphabet with at least two symbols. Put $P=Q\times A^{\mathbb Z}$. Let $\Delta$ be a partial one-step map from $(Q\setminus\{q_h\})\times A^{\mathbb Z}$ to $P$ with no value in $\{q_0\}\times A^{\mathbb Z}$. A run on a tape $t\in A^{\mathbb Z}$ starts at $(q_0,t)$ and iterates $\Delta$ until it reaches $q_h$ or the next step is undefined, if either occurs. Only reaching $q_h$ counts as halting. Assume every halting run ends at $(q_h,t)$ with its own input tape $t$. Define the partial map $\widehat\Delta$ on $P$ by keeping the steps of $\Delta$ and adding $\widehat\Delta(q_h,u)=(q_0,u)$ for every $u\in A^{\mathbb Z}$. Fix an input $t$ whose original run either halts or is infinite. Let $\phi$ be a generalized shift on $B^{\mathbb Z}$ for a finite nonempty alphabet $B$, and let $e:P\to B^{\mathbb Z}$ be injective. Assume $\phi(e(c))=e(\widehat\Delta(c))$ at each step from a configuration $c$ encountered by iterating $\widehat\Delta$ from $(q_0,t)$. Then $\phi^m(e(q_0,t))=e(q_0,t)$ for some integer $m\ge 1$ if and only if the original run on $t$ halts.

## Depends on

- [Generalized shift on two-sided sequences](generalized-shift.md)

## Proof depends on

None.

## Sources

- R. Cardona, E. Miranda and D. Peralta-Salas, "Looking at Euler flows through a contact mirror: universality and undecidability", European Congress of Mathematics (Portorož, 2021), EMS Press, 2023, pp. 367–393, doi:10.4171/8ecm/31; arXiv:2107.09471v1, Section 3.3, proof of Corollary 3.7, p. 18.
