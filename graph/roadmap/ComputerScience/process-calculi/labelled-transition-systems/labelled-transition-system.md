# Labelled transition systems and their labelled runs

Fix a set $\Lambda$, whose elements are called labels. A labelled transition system $T$ over
$\Lambda$ is a set $S$, whose elements are the states of $T$, together with one binary relation on
$S$ for every label $a \in \Lambda$. A pair $(s, s')$ in the relation for $a$ is a step (or
transition) of $T$ from $s$ to $s'$ carrying the label $a$, written $s \xrightarrow{a} s'$. Nothing
is assumed finite, and from a given state a given label may lead nowhere, to exactly one state or to
several states.

A labelled run of $T$ is a finite alternating sequence of states and labels

$$
s_0 \xrightarrow{a_1} s_1 \xrightarrow{a_2} s_2 \cdots \xrightarrow{a_n} s_n
$$

where $n \ge 0$, every $s_k$ lies in $S$, every $a_k$ lies in $\Lambda$, and
$s_{k-1} \xrightarrow{a_k} s_k$ is a step of $T$ for each $k = 1, \dots, n$. Two labelled runs are
the same only when they have the same states and the same labels, in the same order. The run starts
at $s_0$, ends at $s_n$, has length $n$ and has label word $a_1 a_2 \cdots a_n$. For a finite word
$w$ over $\Lambda$, write $s \xrightarrow{w} s'$ when some labelled run that starts at $s$ and has
label word $w$ ends at $s'$. When $n = 0$ the run consists of $s_0$ alone and its label word is the
empty word $\varepsilon$; hence $s \xrightarrow{\varepsilon} s'$ holds exactly when $s' = s$.
Runs that record only their states, each step being carried by some label, are related to labelled
runs in
[A finite run of states gives a labelled execution through the same states](execution-of-finite-run.md).

## Depends on

None.

## Sources

- P. Jančar and S. Schmitz, "Bisimulation equivalence of first-order grammars is
  ACKERMANN-complete", in *34th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS
  2019)*, 2019, pp. 1–12, doi:10.1109/LICS.2019.8785848 (not read; unverified); read in
  arXiv:1901.07170v1 (<https://arxiv.org/abs/1901.07170v1>): Section 3.1, p. 5 (a labelled
  transition system given by its states, its actions and one transition relation on the states for
  each action), Section 2.3, p. 4 (the transition relations extended from actions to words), and
  Section 6.1.2, p. 16 (a step along a word as a chain of states joined by transitions whose
  actions spell the word, stated there for systems that may also have silent steps).
