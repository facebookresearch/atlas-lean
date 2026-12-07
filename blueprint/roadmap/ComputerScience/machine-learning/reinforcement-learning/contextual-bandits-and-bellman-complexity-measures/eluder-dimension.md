# Eluder dimension

Let $\mathcal{F}$ be a class of functions $\mathcal{A} \to \mathbb{R}$ on a set $\mathcal{A}$ of actions, and
$\varepsilon > 0$. An action $a \in \mathcal{A}$ is **$\varepsilon$-dependent** on actions
$a_1, \dots, a_n \in \mathcal{A}$ with respect to $\mathcal{F}$ if any pair of functions $f, \tilde f \in \mathcal{F}$
satisfying $\sqrt{\sum_{i=1}^n (f(a_i) - \tilde f(a_i))^2} \le \varepsilon$ also satisfies
$f(a) - \tilde f(a) \le \varepsilon$; it is **$\varepsilon$-independent** of $a_1, \dots, a_n$ with respect to
$\mathcal{F}$ if it is not $\varepsilon$-dependent on them. The **$\varepsilon$-eluder dimension**
$\dim_E(\mathcal{F}, \varepsilon)$ is the length of the longest sequence of elements in $\mathcal{A}$ such that, for
some $\varepsilon' \ge \varepsilon$, every element is $\varepsilon'$-independent of its predecessors.

## Remarks

*The source.* Russo and Van Roy state: "Definition 2. An action $a \in \mathcal{A}$ is $\epsilon$-dependent on actions
$\{a_1, ..., a_n\} \subseteq \mathcal{A}$ with respect to $\mathcal{F}$ if any pair of functions
$f, \tilde f \in \mathcal{F}$ satisfying $\sqrt{\sum_{i=1}^n (f(a_i) - \tilde f(a_i))^2} \le \epsilon$ also satisfies
$f(a) - \tilde f(a) \le \epsilon$. Further, $a$ is $\epsilon$-independent of $\{a_1, .., a_n\}$ with respect to
$\mathcal{F}$ if $a$ is not $\epsilon$-dependent on $\{a_1, .., a_n\}$." and "Definition 3. The $\epsilon$-eluder
dimension $\dim_E(\mathcal{F}, \epsilon)$ is the length $d$ of the longest sequence of elements in $\mathcal{A}$ such
that, for some $\epsilon' \ge \epsilon$, every element is $\epsilon'$-independent of its predecessors." (Section 7.2,
p. 18), for "a set of actions $\mathcal{A}$ and a set of real-valued functions
$\mathcal{F} = \{f_\rho : \mathcal{A} \mapsto \mathbb{R} \mid \rho \in \Theta\}$" (Section 3, p. 4). The statement
above writes the actions $a_1, \dots, a_n$ as a finite sequence, over which the source's sum runs.

## Depends on

- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Sources

- D. Russo, B. Van Roy, "Learning to Optimize via Posterior Sampling", Mathematics of Operations Research 39 (2014),
  arXiv:1301.2609 (version 5, whose page numbers are given), Section 3 (p. 4) and Section 7.2, Definitions 2 and 3
  (p. 18).
- C. Jin, Q. Liu, S. Miryoosefi, "Bellman Eluder Dimension: New Rich Classes of RL Problems, and Sample-Efficient
  Algorithms", NeurIPS (2021), arXiv:2102.00815, Definitions 4 and 5.
