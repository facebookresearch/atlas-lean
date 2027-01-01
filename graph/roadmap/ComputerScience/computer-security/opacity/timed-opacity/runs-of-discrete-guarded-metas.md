# Runs and location reachability in discrete guarded METAs

A state of a discrete guarded multi-energy timed automaton consists of a location and nonnegative clock and energy valuations satisfying its invariant. A **run** starts at the initial location with all values zero. It makes finitely many steps, possibly none. Each step consists of:

1. A delay $d\in\mathbb R_{\ge 0}$. For every $t\in[0,d]$, adding $t$ to all clocks and leaving all energies unchanged must satisfy the current invariant.
2. An edge from the current location whose guard holds after the delay. Reset exactly the indicated clocks to zero, add the offsets to the respective energies and move to the destination. The result must be a state, so in particular no energy may become negative.

The duration is the sum of the delays, with no further wait after the last edge. The final energy vector is the energy valuation at the end. A location is **reachable** if it occurs in a run, including at the start; the run need not reach a final location.

For a reachability input append one target location index to the automaton record before checking for trailing data. Let $Z(n)$ mean that $n$ codes such a pair with one clock $x$, two energies and invariant $x=0$ at every location, and that its target is reachable. Write this invariant as $x\le 0$ followed by $x\ge 0$. Other inputs, including malformed ones, have $Z(n)$ false.

## Depends on

- [Discrete guarded multi-energy timed automata](discrete-guarded-metas.md)

## Proof depends on

None.

## Sources

- Étienne André and Lydia Bakiri, *Opacity problems in multi-energy timed automata*, [extended author version of the SAC 2026 paper](https://arxiv.org/pdf/2512.04950v1) (arXiv:2512.04950v1, 2025), §2.1, Definition 2 and the run and reachability conventions on p. 3; §5, proof sketch of Proposition 2, p. 6 and §E.1.2, Lemma 1 and Corollary 1, pp. 16–17 (the zero-time restriction used for $Z$).
