# Distinguished structure in a low-entropy sample

This page asks when a sample of RNA secondary structures, drawn from a Boltzmann ensemble, must contain one structure that carries most of the probability mass. The question is answered in terms of the structural entropy of the sample.

**Setting.** Let $\Omega$ be a (sampled) Boltzmann ensemble of secondary structures of an RNA sequence, each structure $s$ having probability $p(s)$. A *sample* is a multiset of $N$ structures, and in it $p(s)$ is the multiplicity of $s$ divided by $N$. Its *structural entropy* is $H(\Omega)=-\sum_{s\in\Omega}p(s)\log_2p(s)$, where $\log_2$ is the logarithm to base 2. Below, $p$ denotes the unknown of the equation $-p\log_2p-(1-p)\log_2(1-p)=E$.

**Proposition.** If a sample has structural entropy $E\in[0,1]$, it contains a structure of probability at least $f(E)$, where $f(E)\in[1/2,1]$ solves $-p\log_2p-(1-p)\log_2(1-p)=E$. For example $f(1)=0.5$, $f(0.469)\approx0.9$, $f(0.286)\approx0.95$.

## Expansion

Iterating base-pair queries builds an *ensemble tree* whose leaves have low entropy. By this proposition, once entropy drops below about $0.47$ bits, a single structure carries 90% of the mass.

## Depends on

None.

## Proof depends on

None.

## Sources

- Thomas J. X. Li, Christian M. Reidys, "On an enhancement of RNA probing data using Information Theory", arXiv:1909.05744: Section 4, Proposition 1. <https://doi.org/10.48550/arXiv.1909.05744>
