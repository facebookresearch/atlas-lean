# Labelled transition systems and labelled runs

A *labelled transition system* is a triple $T = (S, \Lambda, \to)$ of a set $S$ of states, a set $\Lambda$
of labels and a transition relation ${\to} \subseteq S \times \Lambda \times S$. Write
$s \xrightarrow{a} t$ when $(s, a, t) \in {\to}$, and call it a transition from $s$ to $t$ labelled $a$. No
set is assumed finite, and a state may have no transition, one transition or several transitions with
a given label.

A *labelled run* of $T$ of length $n \ge 0$ from a state $s_0$ is a sequence
$s_0 \xrightarrow{a_1} s_1 \xrightarrow{a_2} \cdots \xrightarrow{a_n} s_n$ of states
$s_0, \dots, s_n \in S$ and labels $a_1, \dots, a_n \in \Lambda$ with $s_{i-1} \xrightarrow{a_i} s_i$ for
every $i = 1, \dots, n$. It ends at $s_n$, and its *label word* is $a_1 a_2 \cdots a_n$. A run of length
$0$ is a single state, with the empty label word.

A state $t$ is *reachable* from a state $s$ in $T$ when some labelled run of $T$ from $s$ ends at $t$;
every state is reachable from itself by the run of length $0$. For a set $I \subseteq S$, the states
reachable from $I$ are those reachable from some state of $I$.

## Depends on

None.

## Sources

- E. A. Lee and S. A. Seshia, *Introduction to Embedded Systems: A Cyber-Physical Systems Approach*,
  second edition, version 2.2, MIT Press, 2017: the update relation of a nondeterministic state machine,
  which sends a state and an input to a set of possible next states with outputs (Section 3.5.1,
  p. 66), its execution traces, written as chains of states joined by transitions labelled with
  input and output valuations (Section 3.6, pp. 69–70), and the states reachable from the initial
  state on some input sequence (Section 3.4, p. 63). The book works with these machines and does not
  use the term labelled transition system; the triple with an arbitrary label set, the runs of finite
  length from any state and reachability from an arbitrary set of states, as stated here, go beyond
  it. <https://ptolemy.berkeley.edu/books/leeseshia/releases/LeeSeshia_DigitalV2_2.pdf> (file
  SHA-256 `900384867d4d3eda846c0dcf285ec2a8479654bccfc839bbb63a51623378aa0c`)
