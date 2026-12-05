# Slaman–Wehner theorem: a structure computable from exactly the non-computable sets

The degree spectrum of a structure need not have a least element: there is a structure that every non-computable oracle can present but that has no computable copy.

**Theorem (Slaman; Wehner).** There is a countable graph $\mathcal W$ whose degree spectrum is

$$
\operatorname{DgSp}(\mathcal W) = \{\, X \in 2^{\mathbb N} : X \text{ is not computable} \,\}.
$$

In words: $\mathcal W$ has no computable copy, and every non-computable $X$ computes a copy of $\mathcal W$.

**Coding families of sets.** Say that $X$ *can enumerate* a family $\mathcal S$ of subsets of $\mathbb N$ if there is an $X$-c.e. set $W \subseteq \mathbb N$ whose columns $W^{[n]} = \{ m : \langle n, m \rangle \in W \}$ satisfy $\mathcal S = \{ W^{[n]} : n \in \mathbb N \}$; columns may repeat. For every countable family $\mathcal S$ there is a graph $G^\infty_{\mathcal S}$ such that, for every oracle $X$, $X$ computes a copy of $G^\infty_{\mathcal S}$ if and only if $X$ can enumerate $\mathcal S$. One takes, for each $Y \in \mathcal S$, the flower graph $G_Y$ consisting of one cycle of length $n+3$ for each $n \in Y$, all cycles sharing one common vertex, and lets $G^\infty_{\mathcal S}$ be the disjoint union of infinitely many copies of each $G_Y$, $Y \in \mathcal S$.

**The family.** Let $(W_n)_{n \in \mathbb N}$ be the standard enumeration of the c.e. sets and $\oplus$ the join. Put

$$
\mathcal F = \{\, F \oplus \{n\} : n \in \mathbb N,\ F \subseteq \mathbb N \text{ finite},\ F \neq W_n \,\},
$$

and $\mathcal W = G^\infty_{\mathcal F}$. Then $\operatorname{DgSp}(\mathcal W)$ is the set of oracles that can enumerate $\mathcal F$, and the theorem reduces to: $X$ can enumerate $\mathcal F$ if and only if $X$ is not computable.

*No computable enumeration.* From a computable enumeration of $\mathcal F$ one computes, for each $n$, a c.e. index $g(n)$ of some finite $F$ with $F \oplus \{n\} \in \mathcal F$, so $W_{g(n)} \neq W_n$ for every $n$, contradicting the recursion theorem.

*Every non-computable oracle enumerates $\mathcal F$.* If $X$ is not computable then $Y = X \oplus (\mathbb N \setminus X)$ is not c.e. For fixed $n$, start a set at a finite $F$ and, whenever at a stage $t$ it equals the stage-$t$ approximation of $W_n$, add the least element of $Y$ not yet in it. This can happen only finitely often, since otherwise the set would be $W_n = F \cup Y$, which is not c.e.; so each such set is finite and differs from $W_n$, and every finite $F \neq W_n$ is reached from late enough starts. These sets are enumerated uniformly in $n$ and computably in $X$.

## Depends on

- [Degree spectrum of a countable structure](degree-spectrum-of-a-structure.md)

## Proof depends on

- [Degree spectrum of a countable structure](degree-spectrum-of-a-structure.md)

## Expansion

- Proof prerequisite not yet a page: Kleene's recursion theorem in the form ‘for every total computable g there is n with W_{g(n)} = W_n’ (the existing pages under TheoryOfComputation/computability/kleene-s-recursion-theorem state quine variants, not this fixed-point form).
- Proof prerequisite not yet a page: the bouquet-graph coding (Observation V.25 of the source): X computes a copy of G^∞_S iff X can enumerate S.
- Proof prerequisite not yet a page: for non-computable X, the set X ⊕ (ℕ∖X) is not c.e.

## Sources

- [A. Montalbán, *Computable Structure Theory: Within the Arithmetic*, draft of Part 1 compiled June 25, 2019, posted by the author](https://math.berkeley.edu/~antonio/CSTpart1.pdf): Section V.4.1, Definition V.24, Observation V.25 and Theorem V.26 with its proof (pp. 77–78). Published edition: Perspectives in Logic, Cambridge University Press, 2021, [doi:10.1017/9781108525749](https://doi.org/10.1017/9781108525749); numbering and pages were checked in the posted draft only.
