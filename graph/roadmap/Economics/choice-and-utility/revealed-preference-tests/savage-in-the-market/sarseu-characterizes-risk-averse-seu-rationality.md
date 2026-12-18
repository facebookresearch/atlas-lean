# SARSEU characterizes subjective expected utility rationality

Let $S$ be a nonempty finite set of states and $\Delta_{++} = \{\mu \in \mathbb R^S_{++} : \sum_s \mu_s = 1\}$. A *data set* is a finite collection $(x^k, p^k)_{k=1}^K$ of pairs in $\mathbb R^S_+ \times \mathbb R^S_{++}$ (state-contingent monetary payoffs bought at prices $p^k$ with income $p^k \cdot x^k$). For $p \in \mathbb R^S_{++}$ and $I > 0$ let $B(p, I) = \{y \in \mathbb R^S_+ : p \cdot y \le I\}$. The data set is *SEU rational* if there are $\mu \in \Delta_{++}$ and a concave strictly increasing $u : \mathbb R_+ \to \mathbb R$ such that for every $k$ and every $y \in B(p^k, p^k \cdot x^k)$, $\sum_s \mu_s u(y_s) \le \sum_s \mu_s u(x^k_s)$. It satisfies the *strong axiom of revealed subjective utility* (SARSEU) if for every finite sequence of pairs $(x^{k_i}_{s_i}, x^{k'_i}_{s'_i})_{i=1}^n$, with observations $k_i, k'_i \in \{1, \dots, K\}$ and states $s_i, s'_i \in S$, such that

1. $x^{k_i}_{s_i} > x^{k'_i}_{s'_i}$ for all $i$,
2. each state $s$ appears as $s_i$ (on the left) as many times as it appears as $s'_i$ (on the right), and
3. each observation $k$ appears as $k_i$ as many times as it appears as $k'_i$,

the prices satisfy $\prod_{i=1}^n p^{k_i}_{s_i} / p^{k'_i}_{s'_i} \le 1$.

**Theorem.** A data set is SEU rational if and only if it satisfies SARSEU.

## Depends on

None beyond the definitions on this page.

## Proof depends on

The source's proof (Appendix A, Lemmas 7–13) rests on outside results: a theorem of the alternative over ordered fields (Lemma 9, Stoer-Witzgall Thm 1.6.1), Lemma 8 (proved in Chambers-Echenique 2014, Lemma 12), and Afriat-type first-order conditions (Lemma 7, after Green-Srivastava).

## Sources

- F. Echenique and K. Saito, "Savage in the market", *Econometrica* 83(4) (2015), 1467–1495, <https://doi.org/10.3982/ECTA12273>, Section 2 (states, $\Delta_{++}$, Definition 1 data sets, budget sets, Definition 2 SEU rationality) and Section 3 (SARSEU and Theorem 1, compared against the page image).
