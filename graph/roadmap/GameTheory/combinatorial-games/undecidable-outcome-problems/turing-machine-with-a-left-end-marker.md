# Deterministic Turing machine with a left end marker

A *deterministic Turing machine* $T$ consists of

- a finite set $Q$ of states, an initial state $q_0 \in Q$, and an accepting state
  $q_{\mathrm{accept}} \in Q$ and a rejecting state $q_{\mathrm{reject}} \in Q$, which form the set
  $F = \{q_{\mathrm{accept}}, q_{\mathrm{reject}}\}$ of *halting states*;
- a finite tape alphabet $\Gamma$ containing a left end marker $\natural$ (a dollar sign in the
  source) and a blank symbol $\beta$, and a set $\Sigma \subseteq \Gamma$ of input symbols;
- a partial transition function $\delta$ from $(Q \setminus F) \times \Gamma$ to
  $Q \times \Gamma \times \{\lhd, \rhd\}$,

such that for every state $q \in Q \setminus F$, if $\delta(q, \natural)$ is defined then
$\delta(q, \natural) = (r, \natural, \rhd)$ for some state $r \in Q$.

The *run of $T$ on the empty word* starts in state $q_0$ with tape $\natural\beta\beta\cdots$, whose
cells are numbered $0, 1, 2, \dots$, and with the head on cell $0$, which holds $\natural$. In a
state $p \notin F$ with the head on a cell holding $\alpha$, if $\delta(p, \alpha) = (q, \gamma, d)$ is
defined, one *transition* writes $\gamma$ in that cell, enters state $q$ and moves the head one cell
to the left if $d = \lhd$ and one cell to the right if $d = \rhd$. The run stops when it enters a
halting state, or when it reaches a state $p \notin F$ reading a symbol $\alpha$ with
$\delta(p, \alpha)$ undefined. The machine *halts on the empty word after $m$ transitions* when its
run enters a state of $F$ after exactly $m$ transitions, and it *halts on the empty word* when it
does so for some $m \ge 0$.

The source notes that the input symbols play no role, since the only input it considers is the
empty word.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5.1, the definition of the machine $T$, its halting states $F$, the assumptions
  that the head starts on the left end marker and that $\delta(q, \natural)$, when defined, is
  $(r, \natural, \rhd)$, and the footnote on the input symbols; Section 5.3, the proof of Proposition 29, case $i = 0$
  (the initial configuration).
