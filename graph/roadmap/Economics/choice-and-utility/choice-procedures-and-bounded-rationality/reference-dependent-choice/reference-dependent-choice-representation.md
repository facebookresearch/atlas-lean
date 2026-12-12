# Representation of reference-dependent choice

*Setting.* Let $X$ be a separable metric space and $\mathfrak X$ the set of nonempty compact subsets of $X$ (choice problems). A *choice correspondence* is a map $\mathbf c$ assigning to each $S \in \mathfrak X$ a set with $\emptyset \ne \mathbf c(S) \subseteq S$; write $\mathbf c\{x, y\}$ for $\mathbf c(\{x, y\})$. It is *continuous* if for all convergent sequences $(x_m), (y_m)$ in $X$ with $x_m \in \mathbf c\{x_m, y_m\}$ for every $m$, $\lim x_m \in \mathbf c\{\lim x_m, \lim y_m\}$. For $x, z \in X$:

- $z$ is a *revealed reference* for $x$ if there is $y \in X$ with either $x \in \mathbf c\{x, y, z\} \setminus \mathbf c\{x, y\}$, or $y \in \mathbf c\{x, y\}$ and $\{x, y\} \cap \mathbf c\{x, y, z\} = \{x\}$;
- $z$ is a *potential reference* for $x$ if for every $y \in X$ with $\mathbf c\{x, y, z\} \ne \{z\}$, $x \in \mathbf c\{x, y\}$ implies $x \in \mathbf c\{x, y, z\}$, and $y \notin \mathbf c\{x, y\}$ implies $y \notin \mathbf c\{x, y, z\}$.

A collection $\mathcal T \subseteq 2^S \cap \mathfrak X$ is a *$\mathbf c$-cover* of $S$ if $\bigcup \mathcal T = S$ and $\mathbf c(S) \cap T \ne \emptyset$ for every $T \in \mathcal T$. The axioms:

- No-Cycle: for $x, y, z \in X$, $x \in \mathbf c\{x, y\}$ and $y \in \mathbf c\{y, z\}$ imply $x \in \mathbf c\{x, z\}$.
- Rationality of indifference (RI): for $x, y \in X$, if $\{x, y\} \subseteq \mathbf c(S)$ for some $S \in \mathfrak X$, then $\{x, y\} = \mathbf c\{x, y\}$.
- Reference acyclicity (RA): for $n \ge 2$ and $x_1, \dots, x_n \in X$, if $x_i$ is a revealed reference for $x_{i+1}$ for each $i = 1, \dots, n-1$, then $x_1$ is a potential reference for $x_n$.
- Reference consistency (RCon): for every $S \in \mathfrak X$ and every $\mathbf c$-cover $\mathcal T$ of $S$ with $|T| = 2$ for some $T \in \mathcal T$, there is $T' \in \mathcal T$ with $\mathbf c(T') = \mathbf c(S) \cap T'$.

Fix a symbol $\lozenge \notin X$. For a set $\mathcal U$ of real functions on $X$ and $x \in X$, let

$$\mathcal U^\uparrow(x) = \{y \in X : U(y) \ge U(x) \text{ for every } U \in \mathcal U\}.$$

**Theorem.** A continuous choice correspondence $\mathbf c$ on $\mathfrak X$ satisfies No-Cycle, RA, RCon and RI if and only if there exist a continuous $u : X \to \mathbb R$, a nonempty set $\mathcal U$ of real functions on $X$, and a function $\mathbf r : \mathfrak X \to X \cup \{\lozenge\}$ with $\mathbf r(S) \in S \setminus \mathbf c(S)$ whenever $\mathbf r(S) \ne \lozenge$, such that for every $S \in \mathfrak X$:

1. if $\mathbf r(S) = \lozenge$, then $\mathbf c(S) = \arg\max u(S)$;
2. if $\mathbf r(S) \ne \lozenge$, then $\mathbf c(S) = \arg\max u(S \cap \mathcal U^\uparrow(\mathbf r(S)))$;
3. for every $T \subseteq S$ in $\mathfrak X$ with $\mathbf r(S) \in T$ and $\mathbf c(S) \cap T \ne \emptyset$, $\mathbf r(T) \ne \lozenge$ and $\mathbf c(T) = \arg\max u(T \cap \mathcal U^\uparrow(\mathbf r(S)))$.

## Depends on

None beyond the definitions on this page.

## Sources

- E. A. Ok, P. Ortoleva and G. Riella, "Revealed (p)reference theory", *American Economic Review* 105(1) (2015), 299–321, <https://doi.org/10.1257/aer.20111046>, Section I.A–D (choice problems, choice correspondences and continuity, No-Cycle, RI, Definitions 1–2, RA, $\mathbf c$-covers, RCon) and Section II.A ($\mathcal U^\uparrow$, Theorem 1). 303–308. The page writes $T \in \mathfrak X$ in part 3, so that $\mathbf c(T)$ is defined.
