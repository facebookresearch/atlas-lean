# Key lemma for increasing events

This page asks when an event that builds up through an increasing sequence of events is certain to occur, with no Markov or independence assumption. It is the general probabilistic tool behind the extinction–explosion results for population processes.

Let $\mathbb P$ be a probability measure. Let $E_1\subseteq E_2\subseteq\cdots$ be an increasing sequence of events $E_n$, indexed by the positive integers $n$, with limit $E=\bigcup_{n\ge1}E_n$. An overline denotes the complementary event, so $\overline{E_n}$ is the event that $E_n$ does not occur and $\overline E$ is the event that $E$ does not occur. The symbol $\epsilon$ denotes a fixed number.

**Lemma.** If $E_n$ is an increasing sequence of events with limit $E$ and $\mathbb P(E\mid\overline{E_n})\ge\epsilon>0$ for all $n$, then $\mathbb P(E)=1$.

## Expansion

Write $E=E_n\cup(E\cap\overline{E_n})$, so $1-\mathbb P(E)=\mathbb P(\overline E\cap\overline{E_n})\le(1-\epsilon)\mathbb P(\overline{E_n})$; letting $n\to\infty$ gives $1-\mathbb P(E)\le(1-\epsilon)(1-\mathbb P(E))$, hence $\mathbb P(E)=1$.

## Sources

- Mike Steel, "Reflections on the extinction-explosion dichotomy", arXiv (2014). Section 2, Lemma 1. <https://doi.org/10.48550/arXiv.1409.4713>. Published version: Theoretical Population Biology 101 (2015), 61–66, <https://doi.org/10.1016/j.tpb.2015.03.001>; the locator above refers to the arXiv version.
