# Extensive-form matching mechanisms and obvious strategy-proofness

Let $M$ (men) and $W$ (women) be finite sets. A *preference list* over $W$ is a strict order on a subset of $W$, the acceptable women; $P(W)$ is the set of these lists. A *matching* pairs some men with distinct women. A *matching rule* maps each profile $\bar p \in P(W)^M$ of men's lists to a matching.

A *(one-side-querying) matching mechanism* $I$ consists of:

- a finite rooted tree, with edges directed away from the root;
- a matching $X(n)$ at each leaf $n$;
- a man $Q(n)$ at each internal node $n$, the man asked there;
- a nonempty set $A(e) \subseteq P(W)$ of lists at each edge $e$.

The sets on the edges leaving a node $n$ must be disjoint, and their union must be the set on the last edge leaving a node labeled $Q(n)$ on the path from the root to $n$, or all of $P(W)$ if there is none.

A profile $\bar p$ *passes through* $n$ if, on every edge $e$ of the path from the root to $n$, leaving a node $n'$, the list $p_{Q(n')}$ lies in $A(e)$. Every profile passes through exactly one leaf. The *implemented rule* $C^I$ maps $\bar p$ to $X$ of that leaf. Two lists *diverge* at $n$ if they lie in the sets of two different edges leaving $n$.

$I$ is *obviously strategy-proof* (OSP) for a man $m$ if, for every node $n$ with $Q(n) = m$, and all profiles $\bar p$ and $\bar p'$ passing through $n$ such that $p_m$ and $p'_m$ diverge at $n$, man $m$ weakly prefers $C^I_m(\bar p)$ to $C^I_m(\bar p')$ under $p_m$. That is, his worst outcome from acting truthfully at $n$ is at least his best outcome from any deviation there. $I$ is OSP if it is OSP for every man. A matching rule is *OSP-implementable* if it equals $C^I$ for some OSP mechanism $I$.

## Expansion

Statement prerequisites:

None: the definition uses only finite trees, preference lists and matchings.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Itai Ashlagi and Yannai A. Gonczarowski, "Stable matching mechanisms are not obviously strategy-proof", Journal of Economic Theory (2018), as numbered in the authors' arXiv version (v5), Section 2, Definitions 1–4. <https://doi.org/10.1016/j.jet.2018.07.001>
