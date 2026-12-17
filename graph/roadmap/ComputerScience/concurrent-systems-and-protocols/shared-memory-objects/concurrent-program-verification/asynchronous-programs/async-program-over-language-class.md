# Asynchronous program over an effective full trio

Let $\mathcal C$ be an effective full trio. An asynchronous program over $\mathcal C$ consists of a finite state set $D$, a finite alphabet $\Sigma$ of handler names, a language $L_{d,\sigma,d'}\subseteq\Sigma^*$ in $\mathcal C$ for each $(d,\sigma,d')\in D\times\Sigma\times D$, an initial state $d_0\in D$, and an initial multiset $m_0$ of handlers. A configuration is a pair $(d,m)$ with $d\in D$ and $m:\Sigma\to\mathbb N$ giving the pending multiplicity of each handler. Write $[\sigma]$ for the multiset with one copy of $\sigma$ and no other handlers. A step labeled $\sigma$ from $(d,m)$ to $(d',m')$ is allowed exactly when $m(\sigma)\ge 1$ and some $w\in L_{d,\sigma,d'}$ satisfies $m'=m-[\sigma]+\operatorname{Parikh}(w)$, where the Parikh image of $w$ counts occurrences of each handler and the operations are pointwise. The initial configuration is $(d_0,m_0)$; a configuration is reachable if it can be obtained from this pair by zero or more steps.

## Depends on

- [Effective full trio](effective-full-trio.md)
- [Parikh image of a language](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md)

## Proof depends on

None.

## Sources

- Rupak Majumdar, Ramanathan S. Thinniyam and Georg Zetzsche, “General Decidability Results for Asynchronous Shared-Memory Programs: Higher-Order and Beyond”, Logical Methods in Computer Science 18(4), 2022, doi:10.46298/lmcs-18(4:2)2022, arXiv:2101.08611v4, Section 2, Definition 2.2 and the immediately following transition semantics, p. 2:5.
