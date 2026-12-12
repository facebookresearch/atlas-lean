# One transition of the machine in 2n moves of its rewrite game

Let $T$ be a [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md), with states $Q$, halting states $F$, initial state $q_0$, tape alphabet $\Gamma$, left end marker $\natural$, blank $\beta$ and transition function $\delta$, and let $G_T$ be [its rewrite game](rewrite-game-of-a-turing-machine.md), with language $L_T$ of starting positions. Let $\alpha, \gamma, \theta \in \Gamma$ be tape symbols, $p, q \in Q \setminus F$ states and
$n \ge 1$ an integer. In each of the following cases the word $u$ is rewritten into the word $v$ by
$2n$ moves of $G_T$.

- (i) $\delta(p, \alpha) = (q, \gamma, \rhd)$, $u = \alpha\lhd_A p\#^{4n}\theta$ and
  $v = \gamma\#^{2n}q\rhd_A\theta$.
- (ii) $\delta(p, \alpha) = (q, \gamma, \rhd)$, $u = p\rhd_A\alpha\#^{4n}\theta$ and
  $v = \gamma\#^{2n}q\rhd_A\theta$.
- (iii) $\delta(p, \alpha) = (q, \gamma, \lhd)$, $u = \theta\#^{4n}\alpha\lhd_A p$ and
  $v = \theta\lhd_A q\#^{2n}\gamma$.
- (iv) $\delta(p, \alpha) = (q, \gamma, \lhd)$, $u = \theta\#^{4n}p\rhd_A\alpha$ and
  $v = \theta\lhd_A q\#^{2n}\gamma$.

## Depends on

- [Deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)

## Proof sketch

In case (i), apply (8), then alternately (5), $n$ times, and (4), $n - 1$ times. Case (ii) is the same
with (9) in place of (8). Cases (iii) and (iv) apply (6) or (7), then alternately (3), $n$ times, and (2),
$n - 1$ times.

## Remarks

The source's claims beyond the statement above. The source takes "$p, q \in Q$ be two states" (Section 5.4, Lemma 31).
No settling source backs the case $q \in F$, which the paragraph before the lemma excludes by speaking of "one
(non-halting) transition of $T$".

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5.4, the paragraph before Lemma 31 ("a sufficient condition for a 'complete' simulation of one
  (non-halting) transition of $T$"), Lemma 31 and its proof.
