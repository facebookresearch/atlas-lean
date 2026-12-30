# Computable family of binary hypothesis classes

Let $\mathbb N=\{0,1,\ldots\}$. A binary hypothesis is a total computable function $\mathbb N\to\{0,1\}$. Fix a base class $\widehat{\mathcal H}$ of such hypotheses and a decoding $C:\mathbb N\to\widehat{\mathcal H}$ onto it, where a single algorithm takes a code $e$ and returns a program for $C(e)$. Every program so returned halts with a bit on every input.

A sequence $(\mathcal H_j)_{j\in\mathbb N}$ of nonempty subclasses of $\widehat{\mathcal H}$ is a **computable family** if there is a computably enumerable relation $E\subseteq\mathbb N^2$ such that for each $j\in\mathbb N$,

$$
\mathcal H_j=\{C(e):(j,e)\in E\}.
$$

Computably enumerable means that an algorithm lists all and only the pairs in $E$, with repetitions allowed. Equivalently, a single algorithm given $j$ lists codes for all and only the hypotheses of $\mathcal H_j$. It need not decide membership in the class or signal that a finite list is complete. Nonemptiness means that at least one code is listed for each $j$.

The same notion can be presented by uniformly listing program indices directly, with the promise that every emitted index computes a total binary hypothesis. To obtain a common decoding from such a presentation, dovetail the lists over all $j$ and use positions in the resulting tagged stream as codes. Allow repeated entries so that the stream is infinite even if only finitely many distinct tagged entries occur. The positions tagged with $j$ then give codes for $\mathcal H_j$.

## Sources

- Tom F. Sterkenburg, *On characterizations of learnability with computable learners*, COLT 2022, Proceedings of Machine Learning Research 178 (2022), pp. 3365–3379. [arXiv v2](https://arxiv.org/pdf/2202.05041v2), §2.3 (effective decoding and enumerable representations, arXiv p. 5) and §4.1 (uniform retrieval of a class enumeration, arXiv p. 9). This definition restricts the setting to nonempty classes.
