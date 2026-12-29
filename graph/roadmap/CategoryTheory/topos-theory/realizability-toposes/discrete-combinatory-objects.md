# Discrete combinatory objects

A discrete combinatory object is a set with a family of partial endofunctions that contains the identity and is closed under composition up to extension; Frey uses them to describe categories of partitioned assemblies.

Partial functions are identified with their graphs, compared by inclusion $\subseteq$ and composed as relations. For partial functions $f\colon A \rightharpoonup C$ and $g\colon B \rightharpoonup D$, the partial function $f \times g\colon A \times B \rightharpoonup C \times D$ is defined at $(a, b)$ exactly when $f(a)$ and $g(b)$ are, with value $(f(a), g(b))$, and $\langle f, h \rangle = (f \times h) \circ \delta_A$ for $h\colon A \rightharpoonup E$, where $\delta_A\colon A \to A \times A$ is the diagonal.

**Definition (Frey).**

1. A set $A$ with a set $F_A$ of partial functions $A \rightharpoonup A$ forms a *discrete combinatory object* (DCO) $(A, F_A)$ if $\mathrm{id}_A \in F_A$ and, for all $\alpha, \beta \in F_A$, some $\gamma \in F_A$ satisfies $\beta \circ \alpha \subseteq \gamma$.
2. A *morphism* $f\colon (A, F_A) \to (B, F_B)$ of DCOs is a function $f\colon A \to B$ such that for every $\alpha \in F_A$ some $\beta \in F_B$ satisfies $f \circ \alpha \subseteq \beta \circ f$. For morphisms $f, g\colon (A, F_A) \to (B, F_B)$, write $f \le g$ when $\beta \circ f = g$ for some $\beta \in F_B$, called a *realizer* of $f \le g$. DCOs, their morphisms and these preorders form a locally preordered category $\mathbf{DCO}$, with terminal object $1 = (\{\ast\}, \{\mathrm{id}\})$ and binary products $(A, F_A) \times (B, F_B) = (A \times B, \{\alpha \times \beta : \alpha \in F_A, \beta \in F_B\})$.
3. For a DCO $(A, F_A)$ and a set $I$, functions $\varphi, \psi\colon I \to A$ satisfy $\varphi \le \psi$ when $\alpha \circ \varphi = \psi$ for some $\alpha \in F_A$. With reindexing along $u\colon J \to I$ given by $\varphi \mapsto \varphi \circ u$, this defines a functor $\mathrm{fam}(A, F_A)\colon \mathbf{Set}^{\mathrm{op}} \to \mathbf{Ord}$, $I \mapsto (A^I, \le)$, into preorders and monotone maps: the *family fibration* of $(A, F_A)$.
4. $(A, F_A)$ is *shallow* if the preorder $\mathrm{fam}(A, F_A)(1)$ is equivalent to the one-element preorder, that is, $A$ is nonempty and for all $a, b \in A$ some $\alpha \in F_A$ satisfies $\alpha(a) = b$.
5. $(A, F_A)$ is *cartesian* if the morphisms $!_A\colon (A, F_A) \to 1$ and $\delta_A\colon (A, F_A) \to (A, F_A) \times (A, F_A)$ have right adjoints $\top\colon 1 \to (A, F_A)$ and $\wedge\colon (A, F_A) \times (A, F_A) \to (A, F_A)$ in $\mathbf{DCO}$. Here a right adjoint of $f\colon X \to Y$ is a morphism $g\colon Y \to X$ with $\mathrm{id}_X \le g \circ f$ and $f \circ g \le \mathrm{id}_Y$. As in the source, a cartesian DCO comes with a fixed choice of $\top$ and $\wedge$, and $a \wedge b$ denotes $\wedge(a, b)$.

## Depends on

- [Category](../../categories-and-functors/category.md)

## Proof depends on

None.

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: Conventions 2.1 and Definition 2.2 with the paragraphs after it, pp. 2–3, and §2.1, p. 4.
