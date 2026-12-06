# Complete DNF construction with spiking sub-units

This page is about building a two-stage neuron from spiking dendritic sub-units that computes a given positive Boolean function, with each sub-unit computing one prime term of the function's complete disjunctive normal form. It asks whether this construction works for every positive Boolean function.

Let $x = (x_1, \dots, x_n) \in \{0,1\}^n$ be a binary input. A **two-stage neuron** with $m$ dendritic sub-units has non-negative weight vectors $w_1, \dots, w_m \in \mathbb{R}_{\ge 0}^n$, non-decreasing dendritic activation functions $g_1, \dots, g_m : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$, and somatic threshold $\Theta$; its output is

$$y(x) = \mathbf{1}\Big[ \sum_{j=1}^{m} g_j(w_j \cdot x) \ge \Theta \Big],$$

where $w_j \cdot x$ is the dot product of $w_j$ and $x$, and $\mathbf{1}[P]$ is $1$ when $P$ holds and $0$ otherwise.

A Boolean function $f : \{0,1\}^n \to \{0,1\}$ is **positive** (monotone) if $x \le x'$ componentwise implies $f(x) \le f(x')$.

A **term** is a conjunction $x_{i_1} \wedge \dots \wedge x_{i_r}$ of input variables. A term $t$ is an implicant of $f$ if $t(x) = 1$ implies $f(x) = 1$, and it is a **prime term** of $f$ if, in addition, no term obtained from $t$ by deleting one of its variables is an implicant of $f$. The **complete positive disjunctive normal form** (complete DNF) of a positive $f$ is the disjunction of all its prime terms, all with uncomplemented variables.

A function $g$ on $\mathbb{R}_{\ge 0}$ is **supra-linear** if $g(a + b) > g(a) + g(b)$ for at least one admissible pair $a, b \ge 0$, and **sub-linear** if $g(a+b) < g(a) + g(b)$ for at least one such pair. A **spiking** dendritic activation (zero below a threshold, a fixed height above it) is both supra- and sub-linear.

A sub-unit $j$ **implements** a term $t$ if, for every input $x$, $g_j(w_j \cdot x) = 0$ exactly when $t(x) = 0$. A neuron implements $f$ **through its complete DNF** if it has one sub-unit implementing each prime term of $f$ and $y(x) = f(x)$ for every input $x$.

**Proposition (DNF construction).** With enough spiking sub-units, a two-stage neuron implements every positive Boolean function: one sub-unit per prime term of its complete positive disjunctive normal form.

## Expansion

Every positive Boolean function has a unique complete positive DNF (disjunction of its prime implicants, all with uncomplemented variables). A term on $r$ variables is realized by a unit with unit weights on those variables and a step at $r$ (supra-linear: the unit fires only when all $r$ inputs are on); the soma then fires if any unit fires, an OR.

## Sources

- R. D. Cazé, M. Humphries, B. Gutkin, "Passive dendrites enable single neurons to compute linearly non-separable functions", PLoS Computational Biology 9(2) (2013) e1002867, Results, Proposition 1, <https://doi.org/10.1371/journal.pcbi.1002867>, PMCID PMC3585427.
