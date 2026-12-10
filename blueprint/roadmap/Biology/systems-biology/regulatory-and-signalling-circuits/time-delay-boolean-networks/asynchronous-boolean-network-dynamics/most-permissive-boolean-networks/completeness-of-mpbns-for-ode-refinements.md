# Completeness of MPBNs for ODE refinements

This page asks whether the most permissive semantics of a Boolean network can miss a behaviour of an ODE system that refines it, that is, one that follows the same logic with non-negative real activity values. It carries [Completeness of MPBNs for multivalued networks](completeness-of-mpbns-for-multivalued-networks.md) over to ODE trajectories.

**Most permissive configurations.** Let $\mathbb{B} = \{0, 1\}$ and let $f = (f_1, \dots, f_n) : \mathbb{B}^n \to \mathbb{B}^n$ be a Boolean network. A most-permissive configuration is $x \in \{0, \nearrow, \searrow, 1\}^n$, where $\nearrow$ (increasing) and $\searrow$ (decreasing) are dynamic states that may be read as either Boolean value. Its admissible Boolean interpretations are

$$\gamma(x) = \{ z \in \mathbb{B}^n : x_i \in \mathbb{B} \Rightarrow z_i = x_i \}.$$

A component $i$ may change, independently of all others,

- from $0$ or $\searrow$ to $\nearrow$ if $\exists z \in \gamma(x)$ with $f_i(z) = 1$;
- from $1$ or $\nearrow$ to $\searrow$ if $\exists z \in \gamma(x)$ with $f_i(z) = 0$;
- from $\nearrow$ to $1$, and from $\searrow$ to $0$, at any time.

These rules define the most permissive Boolean network (MPBN) transition relation. An MPBN trajectory is a finite sequence of such transitions.

**ODE refinements.** An ODE system is $F : \mathbb{R}_{\ge 0}^n \to \mathbb{R}^n$, where $F(y)$ is the time derivative of $y$: $\dot y = F(y)$. A trajectory of $F$ from $y$ to $y''$ is a differentiable map $\varphi : [0, T] \to \mathbb{R}_{\ge 0}^n$, for some $T \ge 0$, with $\varphi(0) = y$, $\varphi(T) = y''$ and $\varphi'(t) = F(\varphi(t))$ for all $t$. Since there is no upper bound $m$, the binarizations are defined by the sign structure alone:

$$\beta(y) = \{ y' \in \mathbb{B}^n : y_i = 0 \Rightarrow y'_i = 0 \}.$$

$F$ **refines** $f$ if for all $y$ and $i$: $F_i(y) < 0$ implies $f_i(y') = 0$ for some $y' \in \beta(y)$, and $F_i(y) > 0$ implies $f_i(y') = 1$ for some $y' \in \beta(y)$. The property in question is the completeness of MPBNs for multivalued refinements; ODE refinements can be seen as multivalued networks with $m$ going to infinity.

**Theorem.** The property extends to ODE refinements. That is, if an ODE refinement $F$ of $f$ has a trajectory from $y$ to $y''$, then from every most-permissive configuration $\hat y$ compatible with $y$ ($\hat y_i = 0$ if $y_i = 0$, $\hat y_i \in \{\nearrow, \searrow\}$ otherwise) there is an MPBN trajectory to a configuration $\hat y''$ compatible with $y''$ and consistent with the direction of change ($\hat y''_i = \nearrow$ if $y''_i > y_i$, $\hat y''_i = \searrow$ if $0 < y''_i < y_i$, $\hat y''_i = \hat y_i$ if $y''_i = y_i$). Hence if the MPBN excludes a behaviour, no quantitative model obeying the same logic can show it.

## Expansion

The proof of completeness uses only the signs of $F$, which is why ODE refinements are covered.

## Sources

- L. Paulevé, J. Kolčák, T. Chatain, S. Haar, "Reconciling qualitative, abstract, and scalable modeling of biological networks", Nature Communications 11 (2020), 4256, Supplementary Note 2 (Corollary 1), <https://doi.org/10.1038/s41467-020-18112-5> (PMC7450094).
