# Histories with up-bounded inertial delays

Fix the input of a finite binary network, leaving an excitation map
$F:\{0,1\}^m\to\{0,1\}^m$ for $m\ge 0$ coordinates. Allow zero inputs.
A coordinate $i$ is unstable at $x$ if $x_i\ne F_i(x)$.

For a real upper delay bound $D>0$, a **history** is a right-continuous
piecewise constant function $h:[0,\infty)\to\{0,1\}^m$ with arbitrary
initial state and finitely many changes on each bounded interval.
For each $i$ and $b\in\{0,1\}$ impose both conditions.

- A change of $h_i$ to $b$ at $t>0$ requires a time $0\le v < t$ with
  $F_i(h(r))=b$ and $h_i(r)=1-b$ for all $r\in[v,t)$.
  Simultaneous changes use the same state immediately before $t$.
- For every $u\ge 0$, if $F_i(h(r))=b$ throughout $[u,u+D)$, then
  $h_i(u+D)=b$.

A history with finitely many changes continues forever in its last
state $x$, which must be stable, meaning $F(x)=x$. For $m=0$ the only
history is constant at the empty tuple.

## Expansion

Check the initial-time and half-open interval conventions against the
delay model, including a change exactly at the deadline. Verify the
stable last state condition and the exclusion of infinitely many changes
in bounded time.

## Depends on

- [Binary gate networks and unstable variables](binary-gate-networks.md)

## Proof depends on

None.

## Sources

This definition uses the conventions specified here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §§2.3.1–2.3.2, Definitions 2.5 and 2.9 (not read; unverified).
