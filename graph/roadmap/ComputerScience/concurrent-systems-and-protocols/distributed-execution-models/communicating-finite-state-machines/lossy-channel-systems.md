# Lossy channel systems

A *lossy channel system* is a tuple
$L = \langle S, s_0, A, C, M, \delta \rangle$ where $S$ is a finite set of control states with
initial state $s_0$, $A$ a finite set of actions, $C$ a finite set of channels, $M$ a finite set of
messages, and $\delta$ a finite set of transitions $\langle s_1, \mathit{op}, s_2 \rangle$ whose
label $\mathit{op}$ is a send $c!m$, a receive $c?m$ (with $c \in C$, $m \in M$), or an action
$a \in A \cup \{\tau\}$. Equality of channels is decidable. The system carries its semantics:
the initial global state, the labelled steps and the computations, each given exactly by the
clauses below.

**Semantics.** A global state is $\langle s, w \rangle$ with $s \in S$ and $w : C \to M^*$ giving
the contents of each channel; the initial global state is $\langle s_0, \varepsilon \rangle$ with
all channels empty. The steps are:

1. for $\langle s_1, c!m, s_2 \rangle \in \delta$:
   $\langle s_1, w \rangle \to \langle s_2, w[c := w(c) \cdot m] \rangle$ (append $m$ to $c$);
2. for $\langle s_1, c?m, s_2 \rangle \in \delta$:
   $\langle s_1, w[c := m \cdot w(c)] \rangle \to \langle s_2, w \rangle$ (remove $m$ from the head
   of $c$);
3. if $w(c) = x \cdot m \cdot y$ then
   $\langle s, w \rangle \to \langle s, w[c := x \cdot y] \rangle$ (lose a message anywhere in a
   channel);
4. for $\langle s_1, a, s_2 \rangle \in \delta$:
   $\langle s_1, w \rangle \xrightarrow{a} \langle s_2, w \rangle$.

Steps of the first three kinds carry no label; a step of the fourth kind carries the label $a$,
which is $\tau$ or a visible action.

A *computation* is an infinite sequence $\gamma_0 \gamma_1 \cdots$ of global states with
$\gamma_0$ initial such that each $\gamma_{i+1}$ is a successor of $\gamma_i$ by a step of any
kind, or $\gamma_i$ has no successor and $\gamma_{i+1} = \gamma_i$ (a deadlocked state is repeated
forever).

## Sources

- [P. A. Abdulla and B. Jonsson, *Undecidable verification problems for programs with unreliable channels*, ICALP 1994, LNCS 820, pp. 316–327 (Definition 2.1; the semantics and computations of Section 2)](<https://doi.org/10.1007/3-540-58201-0_78>), read in the authors' archived copy at <https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94.ps>: Definition 2.1, the semantics and computations of Section 2, and Theorem 3.1 of that copy; journal version [P. A. Abdulla and B. Jonsson, *Undecidable verification problems for programs with unreliable channels*, Information and Computation 130(1) (1996), pp. 71–90](<https://doi.org/10.1006/inco.1996.0083>) (not read; unverified). The decidable equality of channels is this definition's convention.
