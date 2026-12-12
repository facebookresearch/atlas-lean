# Cho–Sobel D1 uniqueness in monotone signaling games

In monotone signaling games with single crossing and finitely many types, the D1 criterion selects a unique equilibrium outcome: low types separate as cheaply as possible and any pooling occurs only among the highest types at the highest signal.

**Setting.** A monotone signaling game as in the linked definition with finitely many types $t_1<\dots<t_n$, signals in a compact interval $S=[\underline{s},\overline{s}]$, responses in a compact interval, $U$ continuous, and the receiver's best response continuous in beliefs. Assume each type's full-information optimum lies in $S$.

**Definition (D1).** An equilibrium satisfies D1 if, for each unsent signal $s$, beliefs put zero weight on any type $t$ whose set of weakly profitable admissible receiver best responses is a proper subset of another type's set of strictly profitable admissible receiver best responses. A receiver response is admissible if it is optimal at some posterior over the candidate types. A message strictly unprofitable for every type under every admissible response does not trigger a deletion.

**Theorem (Cho and Sobel 1990).** There is a unique equilibrium outcome satisfying D1. In it there is $k\in\{1,\dots,n+1\}$ such that types $t_1,\dots,t_{k-1}$ send distinct signals below $\overline{s}$, with $t_1$ at its full-information optimum and each binding type indifferent to mimicking the next, while types $t_k,\dots,t_n$ pool at $\overline{s}$; $k=n+1$ means full separation.

## Expansion

- Use D1 and single crossing to force off-path beliefs onto the highest type willing to deviate.
- Show pooling below $\overline{s}$ is broken by a slightly higher signal that only higher types gain from.
- Build the least-cost separating sequence inductively and show any D1 outcome coincides with it, allowing a pool at the upper bound.

## Depends on

- [Monotone signaling game](monotone-signaling-game.md)

## Proof depends on

- [Monotone signaling game](monotone-signaling-game.md)
- [Banks–Sobel divine equilibria](banks-sobel-divinity.md)

## Sources

- [Cho and Sobel (1990), Strategic Stability and Uniqueness in Signaling Games, Journal of Economic Theory 50, 381–413](https://doi.org/10.1016/0022-0531(90)90009-9)
