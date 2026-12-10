# Acceptance condition of the check

For all bit strings $x$ and $w$, the check accepts
$(x, w)$ iff $x$ decodes to a binary CSP instance $i$ with domain list
$(D_0, \dots, D_{n-1})$ and constraint list $C$, $w$ decodes to a list $a$ of natural numbers,
$i$ is well formed, $a$ has length $n$, $a_d \in D_d$ for every $d < n$, and
$(a_j, a_k) \in P$ for every constraint $(j, k, P) \in C$, where $a_i$ reads as $0$ for $i \ge n$.
