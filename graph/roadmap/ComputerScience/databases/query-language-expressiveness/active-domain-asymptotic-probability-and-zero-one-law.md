# Active-domain asymptotic probability and zero-one law

Fix a countably infinite underlying domain $\mathrm{dom}$ containing the positive integers $\{1, 2, \dots\}$, and a finite nonempty database schema $\mathbf{R}$ in which every relation symbol has arity at least $1$. A *sentence* over $\mathbf{R}$ is a total Boolean query $q$ mapping every finite database instance $I$ over $\mathbf{R}$ to either $\mathrm{true}$ or $\mathrm{false}$ (represented in the relational model by the $0$-ary relations $\{\langle\rangle\}$ and $\emptyset$, respectively). For a finite instance $I$ over $\mathbf{R}$, its *active domain* $\mathrm{adom}(I)$ is the set of all elements of $\mathrm{dom}$ occurring in at least one tuple of $I$.

Let $\mathcal{C}$ be a specified class of finite instances over $\mathbf{R}$ (by default, the class of all finite instances over $\mathbf{R}$; other examples include the class of finite loopless directed graphs over a single binary relation symbol $G$), and let

$$S_{\mathcal{C}} = \{n \in \mathbb{N} \mid \exists I \in \mathcal{C},\ \mathrm{adom}(I) = \{1, \dots, n\}\}$$

be the set of active-domain sizes with a nonempty instance family in $\mathcal{C}$ (taking $\{1, \dots, 0\} = \emptyset$). For a sentence $q$ over $\mathbf{R}$ and each $n \in S_{\mathcal{C}}$, the *active-domain fraction* $\mu_n(q)$ on $\mathcal{C}$ is

$$\mu_n(q) = \frac{\lvert\{I \in \mathcal{C} \mid q(I) = \mathrm{true} \text{ and } \mathrm{adom}(I) = \{1, \dots, n\}\}\rvert}{\lvert\{I \in \mathcal{C} \mid \mathrm{adom}(I) = \{1, \dots, n\}\}\rvert}.$$

When $S_{\mathcal{C}}$ is unbounded (infinite), a sentence $q$ is *almost surely true* on $\mathcal{C}$ if $\lim_{n \to \infty,\ n \in S_{\mathcal{C}}} \mu_n(q)$ exists and equals $1$, and *almost surely false* on $\mathcal{C}$ if $\lim_{n \to \infty,\ n \in S_{\mathcal{C}}} \mu_n(q)$ exists and equals $0$. A query language $L$ *has an active-domain zero-one law* on $\mathcal{C}$ (or over $\mathbf{R}$, when $\mathcal{C}$ consists of all finite instances over $\mathbf{R}$, for which $S_{\mathcal{C}} = \mathbb{N}$) if every sentence in $L$ is either almost surely true or almost surely false on $\mathcal{C}$.

## Depends on

- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)

## Related topics

- [Proportion of labelled structures satisfying a sentence](../../../Logic/model-theory/zero-one-law-for-first-order-logic/sat-fraction.md): the labelled finite-structure measure on a fixed universe $\{1, \dots, n\}$ without the active-domain equality condition $\mathrm{adom}(I) = \{1, \dots, n\}$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition, <http://webdam.inria.fr/Alice/pdfs/all.pdf>): Section 17.3, Definitions 17.3.3-17.3.4 and the definition of $\mu_n(q)$, p. 441; Section 3.1, p. 31, and Section 3.3, p. 32 (database schemas, instances and $0$-ary relations); Section 16.1, Definition 16.1.6, p. 421 (queries).
