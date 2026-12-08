# Automaton embedding and the generating function of pattern counts

**Setting.** Let $X_1,\dots,X_\ell$ be an order-$d$ Markov chain over a finite alphabet $\mathcal A$, with starting distribution $\mu$ on $\mathcal A^d$ and position-dependent transition probabilities $\pi_{i+d}(a,b)$ from the $d$-letter context $a$ to the letter $b$. Let $\mathcal W$ be a finite set of words (no word shorter than $d$), and let $N_\ell$ be the number of positions $i$ at which some word of $\mathcal W$ ends, $N_\ell = \sum_{i} \mathbf 1\{X_1\cdots X_i \in \mathcal A^*\mathcal W\}$. Let $(\mathcal Q, \sigma, \mathcal F, \delta)$ be a deterministic finite automaton recognizing $\mathcal A^*\mathcal W$ (texts ending with an occurrence) that is non $d$-ambiguous, i.e. each state is reached by at most one length-$d$ suffix.

**Theorem (Markov chain embedding).** The state sequence $Y_i = \delta(\sigma, X_1\cdots X_i)$, restricted to the reachable set $\mathcal Q'$ of states, is a (heterogeneous) order-1 Markov chain whose transition probability from $p$ to $q$ is the sum, over the letters $b$ with $\delta(p,b) = q$, of the source probability of letter $b$ after the context determined by $p$. Split its transition matrix as $T_{i+d} = P_{i+d} + Q_{i+d}$, where $Q_{i+d}$ holds the transitions into final states $\mathcal F$ (each completing an occurrence) and $P_{i+d}$ the others. The pattern complexity is $L = |\mathcal Q'|$.

**Proposition (generating function).** If every word of $\mathcal W$ is longer than $d$, then, with $u_d$ the distribution of $Y_d$ (a row vector) and $\mathbf 1$ the all-ones vector,

$$F_\ell(y) = \mathbb E\big[y^{N_\ell}\big] = u_d\Big(\prod_{i=1}^{\ell-d}\big(P_{i+d} + yQ_{i+d}\big)\Big)\mathbf 1^{\mathsf T};$$

for a homogeneous chain, $F_\ell(y) = u_d\,(P + yQ)^{\ell-d}\,\mathbf 1^{\mathsf T}$.

**Set of sequences.** For $r$ independent sequences of lengths $\ell_1,\dots,\ell_r$ with counts $N^{(j)}$ and generating functions $F^{(j)}(y)$, the total count $N = N^{(1)} + \cdots + N^{(r)}$ has $\mathbb E[y^N] = \prod_{j=1}^r F^{(j)}(y)$, and, if every word of $\mathcal W$ is longer than $d$, in the homogeneous case, with $u_d^{(j)}$ the distribution of the embedding chain of sequence $j$ at position $d$,

$$\mathbb E[y^N] = \prod_{j=1}^r u_d^{(j)}\,(P + yQ)^{\ell_j - d}\,\mathbf 1^{\mathsf T}.$$

In that case, truncating polynomials at degree $n_{\max}$, the distribution of $N$ up to $n_{\max}$ is obtained by propagating polynomial-valued state vectors through the sequences (no convolutions needed), or, for homogeneous models, by recycling the powers $(P+yQ)^\ell$ across sequence lengths, with binary exponentiation reducing the dependence on length to logarithmic for low-complexity patterns.

## Remarks

Nuel, Regad, Martin and Camproux assume only that $\mathcal W$ contains no word of length less than $d$, noting that otherwise one may have to count the occurrences already seen in $X_1^d$ (Methods, “Model and notations”, p. 3). Under that assumption alone, their Proposition 2 (Eq 5), Corollary 3 (Eq 6) and Corollary 5 (Eq 9) fail when $\mathcal W$ has a word of length $d \ge 1$: $N_\ell$ counts an occurrence ending at position $d$, which the product, built from the transitions into positions $d+1, \dots, \ell$, never marks. With $d = 1$, $\mathcal W = \{a\}$ and a source that emits $aa$ ($\ell = 2$), $N_2 = 2$ and $\mathbb E[y^{N_2}] = y^2$, while the product gives $y$.

Their Theorem 1 writes the transition probability from $p$ to $q$ (Eq 3, p. 4) as $\pi_{i+d}(\delta^{-d}(p), b)$ when some letter $b$ has $\delta(p, b) = q$. For $d \ge 1$, non $d$-ambiguity leaves at most one such letter, the last letter of the length-$d$ word leading to $q$; for $d = 0$ several letters can lead to the same state, and their probabilities add up. With $\mathcal A = \{a, b, c\}$, $\mathcal W = \{a\}$ and $d = 0$, the letters $b$ and $c$ both lead the starting state back to itself, with probability $\pi(b) + \pi(c)$.

They take the automaton minimal and additionally suppose it non $d$-ambiguous (p. 3). The results use only that it is deterministic, recognizes $\mathcal A^*\mathcal W$ and is non $d$-ambiguous, and a minimal automaton need not be non $d$-ambiguous: for $\mathcal A = \{a, b\}$, $\mathcal W = \{ab\}$ and $d = 2$, the state of the minimal automaton reached by $a$ is reached by both $aa$ and $ba$. The pattern complexity $L$ then depends on the automaton chosen.

The three counterexamples are derived here, not stated in the source.

## Depends on

- [Markov chain with respect to a filtration](../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Probability generating function](../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [The Nerode automaton recognizes its language](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/accepts-nerode-dfa.md)

## Proof depends on

- [Generating function of a sum of independent variables](../../../../Probability/characteristic-functions/probability-generating-functions/pgf-add-of-indep-fun.md)

## Expansion

Because the automaton is deterministic and non $d$-ambiguous, its current state determines the last $d$ letters, so the next letter's law depends only on the state; this gives the embedding. Marking every transition that enters a final state with a formal variable $y$ makes each path's weight $y^{(\text{number of occurrences})}$ times its probability, and summing over end states gives the generating function. Independence of the sequences turns the total count's generating function into a product. Counting in a set of sequences differs from counting in their concatenation: the concatenation creates spurious junction occurrences and uses the wrong starting distribution for each sequence, an edge effect that biases P-values when the chain converges slowly to stationarity.

## Sources

- G. Nuel, L. Regad, J. Martin, A.-C. Camproux, "Exact distribution of a pattern in a set of random sequences generated by a Markov source: applications to biological data", Algorithms for Molecular Biology 5:15 (2010), Eq (1), Theorem 1 (Eqs 2–4), Proposition 2 (Eq 5), Corollary 3 (Eq 6), Proposition 4 and Corollary 5 (Eqs 7–9), pp. 3–4, and Algorithms 1–3, pp. 5–6, <https://doi.org/10.1186/1748-7188-5-15>, PMCID PMC2828453.
