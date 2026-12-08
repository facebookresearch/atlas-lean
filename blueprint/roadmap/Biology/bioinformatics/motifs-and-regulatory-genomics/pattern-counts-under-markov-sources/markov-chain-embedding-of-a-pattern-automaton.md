# Markov chain embedding of a pattern automaton

This page is about counting the occurrences of a finite set of words in a sequence drawn from an order-$d$ Markov source, by reading the sequence with a deterministic finite automaton. It asks what kind of random process the automaton's state sequence is, and how its transitions split by whether they complete an occurrence.

**Setting.** Let $X_1,\dots,X_\ell$ be an order-$d$ Markov chain over a finite alphabet $\mathcal A$. Its starting distribution is $\mu$ on $\mathcal A^d$, with $\mu(a) = \mathbb P(X_1\cdots X_d = a)$. Its position-dependent transition probabilities are $\pi_{i+d}(a,b) = \mathbb P(X_{i+d} = b \mid X_i\cdots X_{i+d-1} = a)$, for $1 \le i \le \ell - d$, from the $d$-letter context $a \in \mathcal A^d$ to the letter $b \in \mathcal A$. Let $\mathcal W$ be a finite set of words (no word shorter than $d$). Let $\mathcal A^*$ be the set of all texts over $\mathcal A$, including the empty text, and let $\mathcal A^*\mathcal W$ be the set of texts that end with an occurrence of a word of $\mathcal W$. Let $(\mathcal Q, \sigma, \mathcal F, \delta)$ be a deterministic finite automaton recognizing $\mathcal A^*\mathcal W$ (texts ending with an occurrence). Here $\mathcal Q$ is its finite set of states, $\sigma \in \mathcal Q$ is its starting state, $\mathcal F \subseteq \mathcal Q$ is its set of final states, and $\delta : \mathcal Q \times \mathcal A \to \mathcal Q$ is its transition function. The function $\delta$ is extended to texts by $\delta(p, aw) = \delta(\delta(p,a), w)$ for $p \in \mathcal Q$, $a \in \mathcal A$ and $w \in \mathcal A^*$. A text $w$ is in $\mathcal A^*\mathcal W$ exactly when $\delta(\sigma, w) \in \mathcal F$. The automaton is non $d$-ambiguous, i.e. each state is reached by at most one length-$d$ suffix. In other words, for every $q \in \mathcal Q$, the set $\delta^{-d}(q)$ of words $a \in \mathcal A^d$ with $\delta(p, a) = q$ for some $p \in \mathcal Q$ is empty or a singleton. In the singleton case, $\delta^{-d}(q)$ also denotes its element.

**Notation.** For $d \le i \le \ell$, let $Y_i = \delta(\sigma, X_1\cdots X_i)$. Let $\mathcal Q'$ be the reachable set of states, that is, the states $\delta(\sigma, w)$ with $w$ a text of length at least $d$. For $p \in \mathcal Q'$ and $d \ge 1$, the context determined by $p$ is the word $\delta^{-d}(p)$. For $d = 0$, it is the empty word. The source probability of letter $b$ after that context, at position $i + d$, is $\pi_{i+d}(\delta^{-d}(p), b)$. For $1 \le i \le \ell - d$, $T_{i+d}$ is the transition matrix of the state sequence from $Y_{i+d-1}$ to $Y_{i+d}$, indexed by $\mathcal Q'$. Its parts are $Q_{i+d}(p,q) = T_{i+d}(p,q)$ when $q \in \mathcal F$, $Q_{i+d}(p,q) = 0$ otherwise, and $P_{i+d}(p,q) = T_{i+d}(p,q) - Q_{i+d}(p,q)$.

**Theorem.** The state sequence $Y_i = \delta(\sigma, X_1\cdots X_i)$, restricted to the reachable set $\mathcal Q'$ of states, is a (heterogeneous) order-1 Markov chain whose transition probability from $p$ to $q$ is the sum, over the letters $b$ with $\delta(p,b) = q$, of the source probability of letter $b$ after the context determined by $p$. Split its transition matrix as $T_{i+d} = P_{i+d} + Q_{i+d}$, where $Q_{i+d}$ holds the transitions into final states $\mathcal F$ (each completing an occurrence) and $P_{i+d}$ the others. The pattern complexity is $L = |\mathcal Q'|$.

## Remarks

In the Theorem 1 of Nuel, Regad, Martin and Camproux, the transition probability from $p$ to $q$ (Eq 3, p. 4) is written as $\pi_{i+d}(\delta^{-d}(p), b)$ when some letter $b$ has $\delta(p, b) = q$. For $d \ge 1$, non $d$-ambiguity leaves at most one such letter, the last letter of the length-$d$ word leading to $q$. For $d = 0$, several letters can lead to the same state, and their probabilities add up. With $\mathcal A = \{a, b, c\}$, $\mathcal W = \{a\}$ and $d = 0$, the letters $b$ and $c$ both lead the starting state back to itself, with probability $\pi(b) + \pi(c)$.

They take the automaton minimal and additionally suppose it non $d$-ambiguous (p. 3). The result uses only that the automaton is deterministic, recognizes $\mathcal A^*\mathcal W$ and is non $d$-ambiguous. A minimal automaton need not be non $d$-ambiguous: for $\mathcal A = \{a, b\}$, $\mathcal W = \{ab\}$ and $d = 2$, the state of the minimal automaton reached by $a$ is reached by both $aa$ and $ba$. The pattern complexity $L$ then depends on the automaton chosen.

The two counterexamples are derived here, not stated in the source.

## Depends on

- [Markov chain with respect to a filtration](../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [The Nerode automaton recognizes its language](../../../../TheoryOfComputation/regular-languages/minimization/myhill-nerode-theorem/accepts-nerode-dfa.md)

## Proof depends on

None.

## Expansion

Because the automaton is deterministic and non $d$-ambiguous, its current state determines the last $d$ letters, so the next letter's law depends only on the state; this gives the embedding.

## Sources

- G. Nuel, L. Regad, J. Martin, A.-C. Camproux, "Exact distribution of a pattern in a set of random sequences generated by a Markov source: applications to biological data", Algorithms for Molecular Biology 5:15 (2010), Theorem 1 (Eqs 2–4), and Proposition 2 for the split $T_{i+d} = P_{i+d} + Q_{i+d}$, pp. 3–4, <https://doi.org/10.1186/1748-7188-5-15>, PMCID PMC2828453.
