# Dependency serialization graph of a multiversion history

Let $H$ be a multiversion history over a set of transactions equipped with a *version order* $\ll$, consisting for each data item $x$ of a total order $\ll_x$ on the set of versions of $x$ comprising the initial (or unborn) version $x_0$ together with all versions of $x$ installed by committed transactions (with $x_0$ least and any committed dead version greatest), whether or not an initializing transaction $T_0$ is included among the vertices of $\mathrm{DSG}(H)$, where each committed transaction $T_m$ that writes $x$ installs a single final version $x_m$. For versions $u$ and $v$ in the domain of $\ll_x$ (explicitly including $u = x_0$, even when no initializing transaction is a vertex of $\mathrm{DSG}(H)$), version $v$ is the *immediate successor* of $u$ in $\ll_x$ (and $u$ is the *immediate predecessor* of $v$) if $u \ll_x v$ and no version $w$ in the domain of $\ll_x$ satisfies $u \ll_x w \ll_x v$.

For distinct committed transactions $T_m \neq T_n$ in $H$, the *item-level transactional dependencies* are defined as follows:

- *Item write-read dependency* ($T_m \xrightarrow{\text{i-wr}} T_n$, also called *directly item-read-depends*): $T_m$ installs a version $x_m$ of some data item $x$ and $T_n$ reads $x_m$.
- *Item write-write dependency* ($T_m \xrightarrow{\text{i-ww}} T_n$, also called *directly write-depends*): $T_m$ installs a version $x_m$ of some data item $x$ and $T_n$ installs the immediate successor $x_n$ of $x_m$ in $\ll_x$.
- *Item read-write antidependency* ($T_m \xrightarrow{\text{i-rw}} T_n$, also called *directly item-anti-depends*): $T_m$ reads a version $u$ of some data item $x$ (either the initial version $x_0$ or a version $x_k$ installed by a committed transaction) and $T_n$ installs the immediate successor $x_n$ of $u$ in $\ll_x$.

When $H$ includes predicate-based reads, each predicate-based read $r_j(P : \mathrm{Vset}(P))$ selects a *version set* $\mathrm{Vset}(P)$ containing one version from the domain of $\ll_x$ for each item $x$ in the relations referenced by the Boolean predicate $P$, where unborn and dead versions do not satisfy $P$. A committed version $x_i$ of an item $x$ (with immediate predecessor $u$ in $\ll_x$, allowing $u = x_0$) *changes the matches* of $r_j(P : \mathrm{Vset}(P))$ if exactly one of $u$ and $x_i$ satisfies $P$. For distinct committed transactions $T_m \neq T_n$ in $H$:

- *Predicate write-read dependency* ($T_m \xrightarrow{\text{pr-wr}} T_n$, also called *directly predicate-read-depends*): $T_n$ performs a predicate-based read $r_n(P : \mathrm{Vset}(P))$ with some $u \in \mathrm{Vset}(P)$ (allowing $u = x_0$ or $u = x_k$) such that $u = x_m$ or $x_m \ll_x u$, and $x_m$ changes the matches of $r_n(P : \mathrm{Vset}(P))$.
- *Predicate read-write antidependency* ($T_m \xrightarrow{\text{pr-rw}} T_n$, also called *directly predicate-anti-depends*): $T_m$ performs a predicate-based read $r_m(P : \mathrm{Vset}(P))$ with some $u \in \mathrm{Vset}(P)$ (allowing $u = x_0$ or $u = x_k$) such that $u \ll_x x_n$, and $x_n$ changes the matches of $r_m(P : \mathrm{Vset}(P))$.

In histories without predicate-based reads, the predicate dependency relations are empty. Combining item and predicate dependencies for distinct committed transactions $T_m \neq T_n$:

- $T_m \xrightarrow{\mathrm{wr}} T_n$ if $T_m \xrightarrow{\text{i-wr}} T_n$ or $T_m \xrightarrow{\text{pr-wr}} T_n$;
- $T_m \xrightarrow{\mathrm{ww}} T_n$ if $T_m \xrightarrow{\text{i-ww}} T_n$;
- $T_m \xrightarrow{\mathrm{rw}} T_n$ (an *antidependency*) if $T_m \xrightarrow{\text{i-rw}} T_n$ or $T_m \xrightarrow{\text{pr-rw}} T_n$.

The *dependency serialization graph* (also called the *direct serialization graph*) $\mathrm{DSG}(H)$ is the edge-labeled directed multigraph whose vertices are the committed transactions of $H$ and which has a directed edge from $T_m$ to $T_n$ ($T_m \neq T_n$) with label $\ell \in \{\mathrm{wr}, \mathrm{ww}, \mathrm{rw}\}$ whenever $T_m \xrightarrow{\ell} T_n$. Write $T_m \to T_n$ when $\mathrm{DSG}(H)$ contains at least one directed edge from $T_m$ to $T_n$.

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)

## Proof depends on

None.

## Sources

- A. Adya, B. Liskov, and P. O'Neil, [*Generalized Isolation Level Definitions*](https://doi.org/10.1109/ICDE.2000.839388), *Proceedings of the 16th International Conference on Data Engineering (ICDE)*, IEEE Computer Society, 2000, pp. 67–78, Sections 4.2–4.4, Definitions 1–7 (version order, version sets, match changes, direct item and predicate dependencies, and the direct serialization graph); open copy: <https://www.cs.cornell.edu/courses/cs6411/2018sp/papers/icde00.pdf>.
- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, and D. Shasha, [*Making Snapshot Isolation Serializable*](https://doi.org/10.1145/1071610.1071615), *ACM Transactions on Database Systems* 30(2), 2005, pp. 492–528, Section 2.1, Definitions 2.1 and 2.2 (pp. 502–504; item-dependency and dependency serialization graph terminology, and the snapshot-isolation specialization); open copy: <https://www.cse.iitb.ac.in/infolab/Data/Courses/CS632/2017/2016/2015/2009/Papers/p492-fekete.pdf>.
