# Strictly sub-linear units cannot implement terms

This page is about which dendritic activations let a single sub-unit of a two-stage neuron compute a conjunction of inputs, and so whether a neuron with only passive (saturating) dendrites can compute a positive Boolean function through its complete disjunctive normal form.

Let $x = (x_1, \dots, x_n) \in \{0,1\}^n$ be a binary input. A **two-stage neuron** with $m$ dendritic sub-units has non-negative weight vectors $w_1, \dots, w_m \in \mathbb{R}_{\ge 0}^n$, non-decreasing dendritic activation functions $g_1, \dots, g_m : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$, and somatic threshold $\Theta$; its output is

$$y(x) = \mathbf{1}\Big[ \sum_{j=1}^{m} g_j(w_j \cdot x) \ge \Theta \Big],$$

where $w_j \cdot x$ is the dot product of $w_j$ and $x$, $(w_j)_i$ is the $i$-th component of $w_j$, and $\mathbf{1}[P]$ is $1$ when $P$ holds and $0$ otherwise.

A Boolean function $f : \{0,1\}^n \to \{0,1\}$ is **positive** (monotone) if $x \le x'$ componentwise implies $f(x) \le f(x')$.

A **term** is a conjunction $x_{i_1} \wedge \dots \wedge x_{i_r}$ of input variables. A term $t$ is an implicant of $f$ if $t(x) = 1$ implies $f(x) = 1$, and it is a **prime term** of $f$ if, in addition, no term obtained from $t$ by deleting one of its variables is an implicant of $f$. The **complete positive disjunctive normal form** (complete DNF) of a positive $f$ is the disjunction of all its prime terms.

A function $g$ on $\mathbb{R}_{\ge 0}$ is **supra-linear** if $g(a + b) > g(a) + g(b)$ for at least one admissible pair $a, b \ge 0$, **sub-linear** if $g(a+b) < g(a) + g(b)$ for at least one such pair, and **strictly** sub-linear if it is sub-linear but not supra-linear. A **saturating** activation (linear up to a ceiling, then flat) is strictly sub-linear; a saturating unit is a sub-unit with a saturating activation.

A sub-unit $j$ **implements** a term $t$ if, for every input $x$, $g_j(w_j \cdot x) = 0$ exactly when $t(x) = 0$. A neuron implements $f$ **through its complete DNF** if it has one sub-unit implementing each prime term of $f$ and $y(x) = f(x)$ for every input $x$.

**Proposition (impossibility).** A sub-unit with a strictly sub-linear activation cannot implement, in the sense above, a conjunction (term) $x_{i_1} \wedge \dots \wedge x_{i_r}$ with $r \ge 2$; hence a neuron whose sub-units are all saturating cannot implement, through its complete DNF, any positive function that has a prime term with at least two variables (a function whose prime terms are single variables, such as $x_1 \vee x_2$, is implemented by one saturating unit per variable).

## Expansion

For the impossibility, let a unit implement $x_{i_1} \wedge \dots \wedge x_{i_r}$ with $r \ge 2$, and put $a = \sum_{l < r} (w_j)_{i_l}$ and $b = (w_j)_{i_r}$. The inputs with exactly $x_{i_1}, \dots, x_{i_{r-1}}$ on, or exactly $x_{i_r}$ on, make the term false, so $g_j(a) = g_j(b) = 0$, while their union makes it true, so $g_j(a + b) > 0 = g_j(a) + g_j(b)$, a supra-linear pair; a strictly sub-linear $g$ has none. (Under a weaker notion, where only the somatic output must match, a single saturating unit such as $g(s) = \min(s, 10)$ with $w = (1, 1)$ and $\Theta = 1.5$ does compute $x_1 \wedge x_2$.)

## Sources

- R. D. Cazé, M. Humphries, B. Gutkin, "Passive dendrites enable single neurons to compute linearly non-separable functions", PLoS Computational Biology 9(2) (2013) e1002867, Results, Proposition 3, and Materials and Methods, Lemma 3, <https://doi.org/10.1371/journal.pcbi.1002867>, PMCID PMC3585427.
