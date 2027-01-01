# Two-stage neurons compute exactly the positive Boolean functions

For a nonnegative integer $n$, represent a binary input by the set $X \subseteq \{1,\ldots,n\}$ of positions at which it is one. A Boolean function $f$ is **positive** if $X \subseteq X'$ implies $f(X) \le f(X')$, with $0 < 1$.

A **two-stage neuron** has $m \ge 0$ dendritic sub-units and a real somatic threshold $\Theta$. Sub-unit $j$ has nonnegative real weights $w_{ji}$ and a nondecreasing activation $g_j : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$. Its response $r_j$ and the neuron's output $y$ are

$$r_j(X) = g_j\Big(\sum_{i \in X} w_{ji}\Big), \qquad y(X) = \mathbf{1}\Big[\sum_{j=1}^{m} r_j(X) \ge \Theta\Big].$$

An empty sum is zero, including the sum over an empty family of sub-units.

An activation $g$ is **spiking** if, for some threshold $t \ge 0$ and height $h > 0$, it is zero for $s < t$ and equals $h$ for $s \ge t$. The threshold may be zero, in particular for the empty conjunction. A **saturating** activation has the form $g(s) = \min(ks,h)$ for some $k,h > 0$.

On a set $D \subseteq \mathbb{R}_{\ge 0}$, an activation is **sub-linear** if $g(a+b) < g(a)+g(b)$ for at least one pair with $a,b,a+b \in D$. It is **supra-linear** if $g(a+b) > g(a)+g(b)$ for at least one such pair. Here **strictly sub-linear** means sub-linear but not supra-linear on all of $\mathbb{R}_{\ge 0}$.

A **term** on a set $T$ of variables is their conjunction: it is true exactly when $T \subseteq X$. A **clause** on a set $C$ is their disjunction: it is true exactly when $C \cap X \ne \varnothing$. The empty conjunction is true and the empty disjunction is false.

- A prime term of $f$ has an inclusion-minimal support $T$ for which $T \subseteq X$ implies $f(X)=1$ for every input $X$. A sub-unit implements the term if its response is zero exactly on the inputs where the term is false.
- A prime clause of $f$ has an inclusion-minimal support $C$ for which $f(X)=1$ implies $C \cap X \ne \varnothing$ for every input $X$. A sub-unit implements the clause if there is one fixed positive height such that its response equals that height on every input where the clause is true and is zero on every other input.

An implementation of $f$ **through its complete positive disjunctive normal form (DNF)** has exactly one sub-unit per prime term, each implementing its term, and $y(X)=f(X)$ for every $X$. An implementation **through its complete positive conjunctive normal form (CNF)** has the same output requirement and exactly one sub-unit per prime clause, each implementing its clause.

Cazé, Humphries and Gutkin state the following results, expressed here with these conventions (Eq. (2), Propositions 1–3 and Materials and Methods, Lemmas 1–3) (not read; unverified).

**Lemma (monotonicity).** Every two-stage neuron as above has a positive Boolean output function.

**Proposition (DNF construction).** Every positive Boolean function admits an implementation through its complete DNF with all sub-units spiking.

**Proposition (CNF construction).** For every positive Boolean function and every assignment of a spiking or saturating activation type to each of its prime clauses, there is an implementation through its complete CNF with the prescribed type for each clause.

**Proposition (impossibility).** No sub-unit with a strictly sub-linear activation implements a term on two or more distinct variables. If a positive Boolean function has such a prime term, it has no implementation through its complete DNF using only saturating sub-units.

## Remarks

The source's claims beyond the statement above. Cazé, Humphries and Gutkin describe spiking activations with a positive threshold as both sub-linear and supra-linear, and saturating activations as strictly sub-linear (Materials and Methods, Lemmas 1–3) (not read; unverified). They also report that a single neuron with passive, saturating dendrites can compute linearly non-separable positive Boolean functions without dendritic spikes (Propositions 1–3) (not read; unverified).

## Sources

- R. D. Cazé, M. Humphries and B. Gutkin, [*Passive dendrites enable single neurons to compute linearly non-separable functions*](https://doi.org/10.1371/journal.pcbi.1002867), PLoS Computational Biology 9(2) (2013), e1002867, PMCID PMC3585427, Eq. (2), Propositions 1–3 and Materials and Methods, Lemmas 1–3 (not read; unverified).
