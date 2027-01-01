# A write-skew history under snapshot isolation

Let $x$ and $y$ be distinct items with initial versions $x_0$ and $y_0$, each holding the integer $50$. Two distinct transactions $T_1$ and $T_2$ each read both items. The designated update of $T_1$ sets $x$ to $-40$, and that of $T_2$ sets $y$ to $-40$. On this input both transactions always perform their designated update: each has read $(50,50)$, and replacing its own item while leaving the other at the value it read preserves $x+y\ge 0$.

With both transactions starting before either commits, snapshot isolation admits the history

$$
r_1[x_0]\,r_1[y_0]\,r_2[x_0]\,r_2[y_0]\,w_1[x_1]\,w_2[y_2]\,c_1\,c_2.
$$

Here $r_i[v]$ reads version $v$, $w_i[v]$ creates version $v$, and $c_i$ denotes the commit event of $T_i$. This history is not one-copy serializable: in either serial order, the second transaction would read the version written by the first, not the corresponding initial version. From the given initial state either transaction alone leaves the sum at $10$, whereas the two commits in the displayed history leave it at $-80$.

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Snapshot isolation with first-committer-wins](snapshot-isolation-model.md)

## Proof depends on

None.

## Sources

- H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil, and P. O'Neil, A Critique of ANSI SQL Isolation Levels, ACM SIGMOD (1995), conference proceedings version, Section 4.2 (history H5 and write skew A5B). https://courses.cs.duke.edu/compsci516/cps216/spring03/papers/berenson-etal-1995.pdf
