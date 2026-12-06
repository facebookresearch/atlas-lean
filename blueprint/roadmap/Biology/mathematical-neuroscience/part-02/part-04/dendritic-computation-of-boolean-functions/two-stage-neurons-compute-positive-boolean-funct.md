# Two-stage neurons compute positive Boolean functions

This page is about the two-stage neuron model of dendritic computation, in which excitatory inputs are summed in separate dendritic sub-units before a somatic threshold. It asks what class of Boolean functions such a neuron can compute when its weights are non-negative and its dendritic activations do not decrease.

Let $x = (x_1, \dots, x_n) \in \{0,1\}^n$ be a binary input. A **two-stage neuron** with $m$ dendritic sub-units has non-negative weight vectors $w_1, \dots, w_m \in \mathbb{R}_{\ge 0}^n$, non-decreasing dendritic activation functions $g_1, \dots, g_m : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$, and somatic threshold $\Theta$; its output is

$$y(x) = \mathbf{1}\Big[ \sum_{j=1}^{m} g_j(w_j \cdot x) \ge \Theta \Big],$$

where $w_j \cdot x$ is the dot product of $w_j$ and $x$, and $\mathbf{1}[P]$ is $1$ when $P$ holds and $0$ otherwise (the Heaviside threshold at the soma).

A Boolean function $f : \{0,1\}^n \to \{0,1\}$ is **positive** (monotone) if $x \le x'$ componentwise implies $f(x) \le f(x')$.

**Lemma.** With non-negative weights and non-decreasing activations, $y$ is a positive Boolean function.

## Expansion

If $x \le x'$ then $w_j \cdot x \le w_j \cdot x'$ for every $j$, each $g_j$ preserves the order, the sum preserves it, and so does the Heaviside threshold.

## Sources

- R. D. Cazé, M. Humphries, B. Gutkin, "Passive dendrites enable single neurons to compute linearly non-separable functions", PLoS Computational Biology 9(2) (2013) e1002867, Materials and Methods, Lemma 1, <https://doi.org/10.1371/journal.pcbi.1002867>, PMCID PMC3585427.
