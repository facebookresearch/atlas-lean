# Machine configuration encoded by a position of the rewrite game

Let $T$ be a [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md), with states $Q$, tape
alphabet $\Gamma$ and blank $\beta$, and let $\rhd_A$ and $\lhd_A$ be the head symbols of
[its rewrite game](rewrite-game-of-a-turing-machine.md). Let $u = a_0 a_1 \cdots a_n$ be a word in

$$\Gamma^*\big((Q\rhd_A\Gamma) + (\Gamma\lhd_A Q)\big)\Gamma^*,$$

that is, a word of tape symbols with one factor $p\rhd_A\alpha$ or $\alpha\lhd_A p$ inserted, where
$p \in Q$ and $\alpha \in \Gamma$.

- $\mathrm{Tape}(u)$ is the infinite sequence $v\beta\beta\cdots$, where $v \in \Gamma^*$ is the word
  obtained from $u$ by erasing each letter in $Q \cup \{\rhd_A, \lhd_A\}$.
- $\mathrm{State}(u)$ is the unique letter of $u$ in $Q$.
- $\mathrm{Head}(u)$ is the integer $j - 1$, where $a_j$ is the letter of $u$ in
  $\{\rhd_A, \lhd_A\}$.

The letter of $\mathrm{Tape}(u)$ at index $\mathrm{Head}(u)$, counting from $0$, is the letter $\alpha$
that the head symbol points at. For instance, if
$u = \natural\alpha_1\alpha_3\alpha_3 p\rhd_A\alpha_2\beta\beta$, then
$\mathrm{Tape}(u) = \natural\alpha_1\alpha_3\alpha_3\alpha_2\beta\beta\cdots$, $\mathrm{State}(u) = p$ and
$\mathrm{Head}(u) = 4$, the index of $\alpha_2$.

## Depends on

- [Deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5.3, Definition 28 and the note and example after it.
