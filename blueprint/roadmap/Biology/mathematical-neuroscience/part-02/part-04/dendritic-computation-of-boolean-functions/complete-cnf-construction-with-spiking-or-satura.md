# Complete CNF construction with spiking or saturating sub-units

This page is about building a two-stage neuron from spiking or saturating dendritic sub-units that computes a given positive Boolean function, one sub-unit per prime clause of its complete conjunctive normal form. It asks whether this works for every positive Boolean function, and what that means for passive dendrites.

Let $x = (x_1, \dots, x_n) \in \{0,1\}^n$ be a binary input. A **two-stage neuron** with $m$ dendritic sub-units has non-negative weight vectors $w_1, \dots, w_m \in \mathbb{R}_{\ge 0}^n$, non-decreasing dendritic activation functions $g_1, \dots, g_m : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$, and somatic threshold $\Theta$; its output is

$$y(x) = \mathbf{1}\Big[ \sum_{j=1}^{m} g_j(w_j \cdot x) \ge \Theta \Big],$$

where $w_j \cdot x$ is the dot product of $w_j$ and $x$, and $\mathbf{1}[P]$ is $1$ when $P$ holds and $0$ otherwise.

A Boolean function $f : \{0,1\}^n \to \{0,1\}$ is **positive** (monotone) if $x \le x'$ componentwise implies $f(x) \le f(x')$. It is **linearly separable** if it equals $x \mapsto \mathbf{1}[w \cdot x \ge \Theta]$ for some weight vector $w$ and threshold $\Theta$ (a single threshold unit with linear summation), and **linearly non-separable** otherwise.

A **clause** is a disjunction $x_{i_1} \vee \dots \vee x_{i_r}$ of input variables. A clause $c$ is an implicate of $f$ if $f(x) = 1$ implies $c(x) = 1$, and it is a **prime clause** of $f$ if, in addition, no clause obtained from $c$ by deleting one of its variables is an implicate of $f$. The **complete positive conjunctive normal form** (complete CNF) of a positive $f$ is the conjunction of all its prime clauses.

A function $g$ on $\mathbb{R}_{\ge 0}$ is **sub-linear** if $g(a+b) < g(a) + g(b)$ for at least one admissible pair $a, b \ge 0$. Both a **spiking** dendritic activation (zero below a threshold, a fixed height above it) and a **saturating** activation (linear up to a ceiling, then flat) are sub-linear. Dendrites whose sub-units are saturating are called **passive**.

A sub-unit $j$ **implements** a clause $c$ if $g_j(w_j \cdot x)$ takes one fixed positive value whenever $c(x) = 1$ and is $0$ when $c(x) = 0$. A neuron implements $f$ **through its complete CNF** if it has one sub-unit implementing each prime clause of $f$ and $y(x) = f(x)$ for every input $x$.

**Proposition (CNF construction).** With enough sub-units that are spiking or saturating, a two-stage neuron implements every positive Boolean function: one sub-unit per prime clause of its complete positive conjunctive normal form. In particular, passive (saturating) dendrites suffice for a single neuron to compute linearly non-separable positive functions, contrary to the view that dendritic spikes are needed.

## Expansion

Every positive Boolean function has a complete positive CNF. A clause is realized by a unit with unit weights and a ceiling at $1$ (sub-linear: one active input already saturates it); the soma, with threshold equal to the number of clause units, computes their AND.

## Sources

- R. D. Cazé, M. Humphries, B. Gutkin, "Passive dendrites enable single neurons to compute linearly non-separable functions", PLoS Computational Biology 9(2) (2013) e1002867, Results, Proposition 2, <https://doi.org/10.1371/journal.pcbi.1002867>, PMCID PMC3585427.
