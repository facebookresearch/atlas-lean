# The ioco conformance relation

Let the implementation $i$ and specification $s$ be labelled transition systems,
each with a designated start state. Both use the same inputs $L_I$ and outputs
$L_U$, tagged to distinguish them, and a separate internal action $\tau$.

In either system, a state is quiescent if it enables neither an output nor a
$\tau$ step. It may still accept inputs. The suspension system adds a self-loop
with a fresh label $\delta$ at exactly the quiescent states.

For $p$ equal to $i$ or $s$ and a finite word $\sigma$ over
$L_I \cup L_U \cup \{\delta\}$, let $p \mathbin{\mathrm{after}} \sigma$ be the
set of states reached from the start in the suspension system by reading
$\sigma$, allowing any finite number of $\tau$ steps before, between and after
observations. The empty word gives exactly the states reachable from the start
by zero or more silent steps. The suspension traces
$\mathrm{Straces}(p)$ are the words for which this set is nonempty.

For a set $Q$ of states, $\mathrm{out}(Q)$ consists of the outputs immediately
enabled at some state in $Q$, together with $\delta$ exactly when $Q$ contains
a quiescent state. In particular, $\mathrm{out}(\emptyset)=\emptyset$.

We write $i \mathrel{\mathbf{ioco}} s$ if and only if both conditions hold:

1. At every state reachable from its start, $i$ can accept each input by a
   transition preceded and followed by zero or more $\tau$ steps. The
   specification need not be input-enabled.
2. For every $\sigma \in \mathrm{Straces}(s)$,
   $\mathrm{out}(i \mathbin{\mathrm{after}} \sigma) \subseteq \mathrm{out}(s \mathbin{\mathrm{after}} \sigma)$.

## Sources

- J. Tretmans, "Model based testing with labelled transition systems", in *Formal Methods and Testing*, LNCS 4949, Springer, 2008, Section 3.4, Definitions 8 and 9 (not read; unverified), and Section 4.1, Definitions 11 and 12 (not read; unverified)
