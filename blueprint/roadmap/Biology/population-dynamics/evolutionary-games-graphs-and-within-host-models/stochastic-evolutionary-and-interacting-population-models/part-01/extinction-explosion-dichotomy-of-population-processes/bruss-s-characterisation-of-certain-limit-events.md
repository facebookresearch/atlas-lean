# Bruss's characterisation of certain limit events

This page gives an exact criterion, credited to Bruss (1980), for when the limit of an increasing sequence of events has probability one. The criterion uses the conditional probabilities of the steps of the sequence.

Let $\mathbb P$ be a probability measure. Let $E_1\subseteq E_2\subseteq\cdots$ be an increasing sequence of events $E_n$, indexed by the positive integers $n$, with limit $E=\bigcup_{n\ge1}E_n$. An overline denotes the complementary event. For an index $i\ge2$, $\mathbb P(E_i\mid\overline{E_{i-1}})$ is the probability that $E_i$ occurs, given that $E_{i-1}$ has not occurred. A strictly increasing sequence $(t_i)$ is a sequence of positive integers $t_0<t_1<t_2<\cdots$. For each $i\ge1$, $E_{t_i}$ is the event of the sequence with index $t_i$, and $\overline{E_{t_{i-1}}}$ is the complement of the event with index $t_{i-1}$. The symbol $\sum_i$ denotes the sum over all $i\ge1$.

**Proposition.** If $E_n$ is an increasing sequence of events with limit $E$, then $\mathbb P(E)=1$ if and only if $\mathbb P(E_1)=1$, or $\mathbb P(E_i\mid\overline{E_{i-1}})=1$ for some $i$, or $\sum_i\mathbb P(E_{t_i}\mid\overline{E_{t_{i-1}}})=\infty$ for some strictly increasing sequence $(t_i)$.

## Sources

- Mike Steel, "Reflections on the extinction-explosion dichotomy", arXiv (2014). Section 2, Remark (c), Proposition 1 (a result credited to F. T. Bruss, "A counterpart of the Borel–Cantelli Lemma", J. Appl. Probab. 17 (1980), 1094–1101). <https://doi.org/10.48550/arXiv.1409.4713>. Published version: Theoretical Population Biology 101 (2015), 61–66, <https://doi.org/10.1016/j.tpb.2015.03.001>; the locator above refers to the arXiv version.
