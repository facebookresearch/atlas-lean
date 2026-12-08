# Tightness of MPBNs for refinements

This page asks whether the most permissive semantics of a Boolean network allows more than its finer models need: whether each of its trajectories between Boolean configurations is shown by some multivalued network that follows the same logic.

**Most permissive configurations.** Let $\mathbb{B} = \{0, 1\}$ and let $f = (f_1, \dots, f_n) : \mathbb{B}^n \to \mathbb{B}^n$ be a Boolean network. A most-permissive configuration is $x \in \{0, \nearrow, \searrow, 1\}^n$, where $\nearrow$ (increasing) and $\searrow$ (decreasing) are dynamic states that may be read as either Boolean value. A Boolean configuration is a most-permissive configuration in $\mathbb{B}^n$. The admissible Boolean interpretations of $x$ are

$$\gamma(x) = \{ z \in \mathbb{B}^n : x_i \in \mathbb{B} \Rightarrow z_i = x_i \}.$$

A component $i$ may change, independently of all others,

- from $0$ or $\searrow$ to $\nearrow$ if $\exists z \in \gamma(x)$ with $f_i(z) = 1$;
- from $1$ or $\nearrow$ to $\searrow$ if $\exists z \in \gamma(x)$ with $f_i(z) = 0$;
- from $\nearrow$ to $1$, and from $\searrow$ to $0$, at any time.

These rules define the most permissive Boolean network (MPBN) transition relation. An MPBN trajectory is a finite sequence of such transitions.

**Refinements.** A multivalued network on $M = \{0, 1, \dots, m\}$ is $F : M^n \to \{-1, 0, 1\}^n$ (the successors of $y$ add $F(y)$ to a subset of components, staying in $M^n$). An asynchronous trajectory of $F$ is a finite sequence of such successor steps. With the binarizations

$$\beta(y) = \{ y' \in \mathbb{B}^n : y_i = 0 \Rightarrow y'_i = 0,\ y_i = m \Rightarrow y'_i = 1 \},$$

$F$ **refines** $f$ if for all $y$ and $i$: $F_i(y) < 0$ implies $f_i(y') = 0$ for some $y' \in \beta(y)$, and $F_i(y) > 0$ implies $f_i(y') = 1$ for some $y' \in \beta(y)$. A multivalued configuration $y \in M^n$ matches a Boolean configuration $x$ when $y_i = 0$ wherever $x_i = 0$ and $y_i = m$ wherever $x_i = 1$.

**Theorem.** If there is an MPBN trajectory between two Boolean configurations, then some multivalued refinement of $f$ has an asynchronous trajectory between matching configurations. So MPBN reachability is the tightest Boolean over-approximation of the reachability of all refinements.

## Sources

- L. Paulevé, J. Kolčák, T. Chatain, S. Haar, "Reconciling qualitative, abstract, and scalable modeling of biological networks", Nature Communications 11 (2020), 4256, Supplementary Note 2 (Theorem 2), <https://doi.org/10.1038/s41467-020-18112-5> (PMC7450094).
