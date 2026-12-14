# Models of a Datalog program are the pre-fixpoints of its immediate consequence operator

Let $P$ be a [Datalog program](../program.md) and $T_P$ its [immediate consequence operator](../t.md), as on
[the monotonicity page](the-immediate-consequence-operator-is-monotone.md), taken on arbitrary sets of facts: $T_P(K)$ consists of the facts of $K$ over relations that head no rule of $P$, together with [the heads](../conseq-2.md) $\nu(A_0)$ of all rules $A_0 \leftarrow A_1, \dots, A_n$ of $P$ and valuations $\nu$ with $\nu(A_1), \dots, \nu(A_n) \in K$. A set of [facts](../fact.md) $K$ is a [model](../is-model.md) of $P$ (it satisfies every rule, read as a universally quantified implication) if and only if $T_P(K) \subseteq K$. In particular every fixpoint of $T_P$ is a model of $P$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Lemma 12.3.1(ii) and (iii) (p. 283). The source defines $T_P$ on instances over the schema of $P$; the operator above extends it to arbitrary sets of facts and agrees with it there.
- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Lemma 35.10(2) and (3) (pp. 324–325).
