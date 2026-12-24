# Multiversion histories with commit and abort events

Let $(T_i)_{i\in I}$ be a finite family of transactions, each with a finite set of operation occurrences and an internal strict partial order $<_i$. Each transaction has exactly one terminal event, either commit $c_i$ or abort $a_i$, and all its other operations precede that event in $<_i$. Those other operations are reads $r_i[x]$ and writes $w_i[x]$ on data items $x$. A transaction writes a given item at most once. A complete multiversion history is a strict partial order on the translations of all these occurrences. Translation replaces $w_i[x]$ by $w_i[x_i]$, which creates version $x_i$ of $x$, and replaces each read $r_j[x]$ by $r_j[x_i]$ for some $i\in I$. It leaves terminal events unchanged and retains the identity of every occurrence. The history order preserves each $<_i$, and every $r_j[x_i]$ follows its producing write $w_i[x_i]$. If $w_j[x]<_j r_j[x]$, the read uses $x_j$. If $r_j[x_i]$ occurs with $i\ne j$ and $c_j$ occurs, then $c_i$ must occur before $c_j$. An initializing transaction can supply the initial versions by writing them. A multiversion history is the restriction of a complete multiversion history to a set of events containing every predecessor of each event in the set. In that restriction, $T_i$ is committed exactly when $c_i$ is present and aborted exactly when $a_i$ is present.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, Concurrency Control and Recovery in Database Systems, Addison-Wesley (1987), authors' free edition, Section 5.2, pp. 146–147, definition of a complete multiversion history, the following paragraph, and the initialization footnote. https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter5.pdf
