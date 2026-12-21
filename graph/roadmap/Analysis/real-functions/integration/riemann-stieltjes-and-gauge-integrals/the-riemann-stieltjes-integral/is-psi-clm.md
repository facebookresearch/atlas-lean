# Hypotheses on a Duhamel operator

For $\tau \in \mathbb{R}$, a map $\Psi$ assigning to integrators $A, B : \mathbb{R} \to \mathbb{R}$ a continuous linear operator $\Psi_{A,B}$ on the bounded functions on $[0, \tau]$ (sup norm) satisfies the Duhamel-operator hypotheses when, for all $A, B$ of bounded variation on $[0, \tau]$:

- for $t \in [0, \tau]$, let $F(u) = \prod_{(0,u]}(1 + dA)$, $G(x) = \prod_{(x,t]}(1 + dB)$ and $h$ be extended by $0$ outside $[0, \tau]$. For a finite set $s$ let $P_s = \{0, t\} \cup \{x \in s : 0 < x < t\}$, and write $x^-$ for the largest element of $P_s$ below $x$, with $x^- = x$ at its least point. Whenever the two-tag sums $\sum_{x \in P_s} F(x^-)\,(h(x) - h(x^-))\,G(x)$ converge to $I$ as $s$ grows (along refinement), $\Psi_{A,B}\, h\, (t) = I$;
- $\|\Psi_{A,B}\| \le 6\, e^{V(A)}\, e^{V(B)}$, with $V(\cdot)$ the total variation on $[0, \tau]$;
- for $d$ with $d(t) = B(t) - A(t)$ on $[0, \tau]$, $\Psi_{A,B}\, d\, (t) = \prod_{(0,t]}(1 + dB) - \prod_{(0,t]}(1 + dA)$.
