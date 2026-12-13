# The rewrite game of a Turing machine

Let $T$ be a [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md), with states $Q$, halting
states $F$, initial state $q_0$, tape alphabet $\Gamma$, left end marker $\natural$, blank $\beta$ and
transition function $\delta$. Its *rewrite game* $G_T$ is the [rewrite game](rewrite-games.md) that
[Of Length Decreasing](of-length-decreasing.md) gives for the following [length-decreasing](length-decreasing.md) rules over the alphabet
$Q \uplus \Gamma \uplus \{\#\} \uplus M$, where $\#$ is a new erasable symbol and
$M = \{\rhd_A, \rhd_B, \lhd_A, \lhd_B\}$ is a set of four new *head symbols*; the rules are numbered as in
the source.

- For every state $q \in Q$, the shift rules

    $$\#\#\#\#\lhd_A q \to \#\lhd_B q\#\# \quad (2), \qquad \#\lhd_B q \to \lhd_A q \quad (3),$$

    $$q\rhd_A\#\#\#\# \to \#\#q\rhd_B\# \quad (4), \qquad q\rhd_B\# \to q\rhd_A \quad (5).$$

- For all states $p, q \in Q \setminus F$ and tape symbols $\alpha, \gamma \in \Gamma$ with
  $\delta(p, \alpha) = (q, \gamma, \lhd)$, the rules

    $$\#\#\#\#\alpha\lhd_A p \to \#\lhd_B q\#\#\gamma \quad (6), \qquad \#\#\#\#p\rhd_A\alpha \to \#\lhd_B q\#\#\gamma \quad (7).$$

- For all states $p, q \in Q \setminus F$ and tape symbols $\alpha, \gamma \in \Gamma$ with
  $\delta(p, \alpha) = (q, \gamma, \rhd)$, the rules

    $$\alpha\lhd_A p\#\#\#\# \to \gamma\#\#q\rhd_B\# \quad (8), \qquad p\rhd_A\alpha\#\#\#\# \to \gamma\#\#q\rhd_B\# \quad (9).$$

- For every state $p \in Q \setminus F$ and tape symbol $c \in \Gamma$ such that
  $\delta(p, c) = (q, d, x)$ for some $q \in F$, $d \in \Gamma$ and $x \in \{\lhd, \rhd\}$, the
  *halting rules*

    $$c\lhd_A p \to q \quad (10), \qquad p\rhd_A c \to q \quad (11).$$

Its *language of starting positions* is

$$L_T = \natural\lhd_A q_0(\# + \beta)^*,$$

the words $\natural\lhd_A q_0 x$ with $x$ a word over $\{\#, \beta\}$. A head symbol marks the cell
that the machine reads, the direction of the head and the player to move, A (the first player) or
B: in $\alpha\lhd_A p$ and in $p\rhd_A\alpha$ the machine is in state $p$ and reads $\alpha$. Each of the
rules (2) to (9) shortens a word by one letter and each of (10) and (11) by two; the source states that "It may be
verified that, thus defined, $G$ is indeed strongly terminating" (the sentence after (12)).

## Depends on

- [Deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md)
- [Rewrite games](rewrite-games.md)
- [Length Decreasing](length-decreasing.md)
- [Of Length Decreasing](of-length-decreasing.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5.1, the alphabet with the head symbols (1), the rules (2) to (11) and the
  language $L$ of starting positions (12).
