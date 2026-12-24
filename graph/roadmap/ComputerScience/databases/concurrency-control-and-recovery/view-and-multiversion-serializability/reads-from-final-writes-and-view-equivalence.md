# Reads-from relation, final writes, and view equivalence of schedules

Let $s$ be a
schedule: a list of read operations $r_t[x]$ and write operations $w_t[x]$ of transactions
$t \in \{0, \dots, n - 1\}$ on data items $x$ of a type $X$. Augment $s$ to
$T_{\mathrm{init}} \cdot s \cdot T_\infty$, where an initial transaction $T_{\mathrm{init}}$
writes every item before $s$ and a final transaction $T_\infty$ reads every item after $s$.

- **Reads-from relation.** For transactions $a \ne b$ of the augmented schedule and an item $x$,
  the transaction $b$ reads $x$ from $a$ in $s$, written $(a, x, b) \in \mathrm{RF}(s)$, if a
  write of $x$ by $a$ precedes a read of $x$ by $b$ in $T_{\mathrm{init}} \cdot s \cdot T_\infty$
  and no other write of $x$ occurs strictly between them. So $T_{\mathrm{init}}$ is the source of
  a read in $s$ that no write of its item in $s$ precedes, and
  $(T_{\mathrm{init}}, x, T_\infty) \in \mathrm{RF}(s)$ exactly when $s$ has no write of $x$.
- **Final writes.** A transaction $i$ of $s$ performs the final write of $x$ in $s$ if
  $(i, x, T_\infty) \in \mathrm{RF}(s)$, that is, some write of $x$ by $i$ is the last write of
  $x$ in $s$.
- **View equivalence and view serializability.** Schedules $s$ and $s'$ are view equivalent if
  $s'$ is a permutation of $s$ (the same operations, each as often) and
  $\mathrm{RF}(s) = \mathrm{RF}(s')$. For each item this preserves the transactions reading its
  initial value, the reads-from pairs between transactions and the final writer. The triples do
  not distinguish repeated reads of an item by one transaction. The permutation need not keep
  the order of a transaction's own operations. The schedule $s$ is view serializable if it is
  view equivalent to some serial schedule, one in which, for any two distinct transactions,
  every operation of one occurs before every operation of the other.

An operation occurs before another in a schedule when an occurrence of the first comes before an
occurrence of the second in the list. In the standard read/write model, a schedule is a finite
schedule of committed transactions in which each transaction reads and writes each item at most
once and reads no item after writing it; the definitions here apply to every schedule. Compare the
decision problem View Serializability Feasible
(`MetaMathlibExt.Complexity.NPComplete.ViewSerializability.ViewSerializabilityFeasible`), stated
there with symbolic values: some serial schedule agrees with the given one on the final value of
every variable and on the value of every read.

## Sources

- [C. H. Papadimitriou, *The Serializability of Concurrent Database Updates*, J. ACM 26(4), 1979, pp. 631–653 (§2) (not read; unverified)](<https://doi.org/10.1145/322154.322158>); G. Weikum and G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the Practice of Concurrency Control and Recovery*, Morgan Kaufmann, 2002 (§3.7.1) (not read; unverified).
