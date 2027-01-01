# Pólya enumeration for a partition-preserving action

Let a finite group $G$ [act](../../../../../GroupTheory/permutation-groups/group-actions/group-action.md) on a finite set $A$ with $n$ elements, and let $A = X \sqcup Y$ be a decomposition into disjoint subsets, either of which may be empty. The action is **partition-preserving** if for every $g \in G$ and $a \in A$ we have $g \cdot a \in X \iff a \in X$ and $g \cdot a \in Y \iff a \in Y$. Then each cycle of the permutation $a \mapsto g \cdot a$, fixed points counted as $1$-cycles, lies inside $X$ or inside $Y$; write $C^X_k(g)$ and $C^Y_k(g)$ for the numbers of its $k$-cycles lying in $X$ and in $Y$. The **bipartite cycle index** of the action is the polynomial

$$\tilde Z_G(x_1,\dots,x_n;\,y_1,\dots,y_n) = \frac1{|G|}\sum_{g\in G}\ \prod_{k=1}^{n} x_k^{C^X_k(g)}\,y_k^{C^Y_k(g)}$$

with rational coefficients.

Let $\Omega_X$ and $\Omega_Y$ be disjoint sets of colours with weights $\omega_X\colon \Omega_X \to \{1,2,3,\dots\}$ and $\omega_Y\colon \Omega_Y \to \{1,2,3,\dots\}$, each taking every value only finitely often, and let

$$f_X(t) = \sum_{i \ge 1} |\omega_X^{-1}(i)|\, t^i, \qquad f_Y(t) = \sum_{i \ge 1} |\omega_Y^{-1}(i)|\, t^i$$

be their generating functions, formal power series in $t$. A colouring $\phi\colon A \to \Omega_X \sqcup \Omega_Y$ is **valid** if $\phi(a) \in \Omega_X \iff a \in X$, and its weight is the pair

$$\Big(\sum_{a \in X} \omega_X(\phi(a)),\ \sum_{a \in Y} \omega_Y(\phi(a))\Big).$$

Call two valid colourings $\phi$ and $\psi$ equivalent if there is $g \in G$ with $\psi(a) = \phi(g \cdot a)$ for all $a \in A$; equivalent colourings have the same weight.

**Theorem.** If the action is partition-preserving, then for all integers $p, q \ge 0$ the number of equivalence classes of valid colourings of weight $(p, q)$ is the coefficient of $x^p y^q$ in the formal power series

$$\tilde Z_G\big(f_X(x), f_X(x^2), \dots, f_X(x^n);\ f_Y(y), f_Y(y^2), \dots, f_Y(y^n)\big)$$

over $\mathbb Q$.

## Depends on

- [Action of a monoid or a group on a set](../../../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [Full cycle type of a permutation of a finite set, fixed points included](../../../../../GroupTheory/permutation-groups/symmetric-groups/permutation-cycle-type.md)

## Proof depends on

- [Burnside's lemma: counting orbits by fixed points](../../../../../GroupTheory/permutation-groups/finite-permutation-groups/burnside-s-lemma/burnside-lemma.md)

## Sources

- Malcolm Hillebrand, Guy Paterson-Jones, George Kalosakas and Charalampos Skokos, "Distribution of Base Pair Alternations in a Periodic DNA Chain: Application of Pólya Counting to a Physical System", *Regular and Chaotic Dynamics* 23 (2018), 135–151, <https://doi.org/10.1134/s1560354718020016>, read as arXiv:1805.06245v1 (2018): §2.2, Definition (Generating Function), eq. (2.5); §2.3, Definition (Partition-Preserving Group Action), Definition (Bipartite Cycle Index), eq. (2.8), Theorem 1 (Bipartite Pólya Enumeration Theorem), eq. (2.9), and its Corollary, eq. (2.12). Theorem 1 assumes only an action "on a finite set $A = X \sqcup Y$", and its proof, eqs. (2.10) and (2.11), uses no nonempty part; for one part empty, §2.2, Definition (Cycle Index), eq. (2.6), and Theorem (Pólya Enumeration Theorem), eq. (2.7).
