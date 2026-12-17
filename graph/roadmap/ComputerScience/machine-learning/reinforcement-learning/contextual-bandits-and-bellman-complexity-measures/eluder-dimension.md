# Eluder dimension

The `ε`-Eluder dimension of `F`: the supremum, in the extended naturals, of the lengths of the
finite lists of actions [admissible](admissible.md) for `F` at `ε`. It is `⊤` when these lengths are unbounded.
The definition accepts any real `ε`.

## Remarks

- *Setting.* `F` is a set of real-valued functions on a set of actions and `ε` a real number. A finite list of actions
  is admissible for `F` at `ε` when there is one `ε' ≥ ε` at which each of its elements is
  [`ε'`-independent](independent.md) of its predecessors, that is, not [`ε'`-dependent](dependent.md) on them.
- **The source's claims beyond the statement above.** Russo and Van Roy's Definition 2 (Section 7.2, p. 18) calls an
  action $a \in \mathcal{A}$ $\epsilon$-dependent on actions $\{a_1, ..., a_n\} \subseteq \mathcal{A}$, relative to
  $\mathcal{F}$, when every two functions $f, \tilde f \in \mathcal{F}$ with $\sqrt{\sum_{i=1}^n (f(a_i) - \tilde
  f(a_i))^2} \le \epsilon$ also have $f(a) - \tilde f(a) \le \epsilon$, and $\epsilon$-independent of $\{a_1, .., a_n\}$
  when it fails to be $\epsilon$-dependent on them. Their Definition 3 (same page) makes the $\epsilon$-eluder dimension
  $\dim_E(\mathcal{F}, \epsilon)$ the largest length $d$ of a sequence in $\mathcal{A}$ in which, for one $\epsilon' \ge
  \epsilon$, each element is $\epsilon'$-independent of those before it. Their setting (Section 3, p. 4) is an action
  set $\mathcal{A}$ together with real-valued functions $\mathcal{F} = \{f_\rho : \mathcal{A} \mapsto \mathbb{R} \mid
  \rho \in \Theta\}$.
- *How the page reads the source.* The page writes the actions $a_1, \dots, a_n$ of Definition 2 as a finite list,
  over which the source's sum runs, and the sequences of Definition 3 as finite lists of actions, in which the
  predecessors of an element are the elements before it. Where the source takes the length of the longest such
  sequence, the page takes the supremum of their lengths in the extended naturals. Dependence, on the page
  [Dependent](dependent.md), has the conclusion $|f(a) - g(a)| \le \varepsilon$, where the source writes
  $f(a) - \tilde f(a) \le \varepsilon$ for any pair of functions $f, \tilde f \in \mathcal{F}$. The page takes
  $\varepsilon$ to be any real number.

## Sources

- D. Russo, B. Van Roy, "Learning to Optimize via Posterior Sampling", Mathematics of Operations Research 39 (2014),
  arXiv:1301.2609 (version 5, whose page numbers are given), Section 3 (p. 4) and Section 7.2, Definitions 2 and 3
  (p. 18).
