# The immediate consequence operator is monotone

For a [Datalog program](../program.md) $P$, the [operator $T_P$](../t.md) maps a set $K$ of [facts](../fact.md) to the
facts of $K$ over relations that head no rule of $P$ together with the heads $\nu(A_0)$ of all rules
$A_0 \leftarrow A_1, \dots, A_n$ of $P$ and valuations $\nu$ with $\nu(A_1), \dots, \nu(A_n) \in K$. For a set of facts
$I$, let $T_{P,I}$ map a set of facts $J$ to the heads $\nu(A_0)$ of all rules of $P$ and valuations $\nu$ with
$\nu(A_1), \dots, \nu(A_n) \in I \cup J$. If no relation of a fact of $I$ heads a rule of $P$ and every relation of a
fact of $J$ heads one, then $T_P(I \cup J) = I \cup T_{P,I}(J)$.

**Lemma.** $T_P$ is monotone: if $K \subseteq K'$ then $T_P(K) \subseteq T_P(K')$. Each $T_{P,I}$ is monotone as well.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Section 12.3, Lemma 12.3.1(i) (p. 283).
- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definition 35.9 and Lemma 35.10(1) (pp. 324–325).
