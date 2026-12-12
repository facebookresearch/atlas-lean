# Quantum Polynomial-Time Dihedral Hidden Subgroup Problem (DHSP)

Is there a quantum algorithm that finds a hidden reflection subgroup of the dihedral group of order $2N$ in time polynomial in $\log N$?

**Question.** For $N\ge 2$ let $D_N=\mathbb{Z}_N\rtimes\mathbb{Z}_2$ be the dihedral group of order $2N$, with elements $(x,b)$ and product $(x,b)(y,c)=(x+(-1)^b y,\,b+c)$. For $d\in\mathbb{Z}_N$ the reflection subgroup is $H_d=\{(0,0),(d,1)\}$. A function $f:D_N\to\{0,1\}^{\ell}$ with $\ell=\mathrm{poly}(\log N)$ is given as a quantum oracle, with the promise that for some $d$ and all $g,h\in D_N$, $f(g)=f(h)$ exactly when $gH_d=hH_d$. Is there a quantum algorithm that, for every $N$ and every such $f$, outputs $d$ with probability at least $2/3$ using time polynomial in $\log N$ (oracle calls counting as one step)? This is the core case of the dihedral hidden subgroup problem; the question may also be asked for cyclic $N=2^n$ only, the case most relevant to lattice problems.

## Depends on

- [BQP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/bqp.md)

## Proof depends on

None.

## What would settle it

A quantum algorithm with running time $\mathrm{poly}(\log N)$ for all $N$ (or for $N=2^n$) settles the question positively. A negative answer would need a lower bound on the time of quantum algorithms, which unconditionally is out of reach; partial evidence would be lower bounds for natural classes of algorithms, such as those that measure coset states one at a time.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Ettinger and Høyer show that $O(\log N)$ queries suffice information-theoretically, but their post-processing takes exponential time. Kuperberg gives a quantum algorithm using time, queries and space $2^{O(\sqrt{\log N})}$, and later a variant with polynomial space and $2^{O(\sqrt{\log N})}$ time. Regev reduces the unique shortest vector problem with polynomial uniqueness gap to a dihedral coset problem, a variant of DHSP with a specific error model: a polynomial-time algorithm for that variant would yield a quantum polynomial-time algorithm for poly($n$)-unique-SVP.

## Sources

- G. Kuperberg, "A subexponential-time quantum algorithm for the dihedral hidden subgroup problem", *SIAM Journal on Computing* 35(1) (2005), [arXiv:quant-ph/0302112v2](https://arxiv.org/abs/quant-ph/0302112v2).
- O. Regev, "Quantum computation and lattice problems", *SIAM Journal on Computing* 33(3) (2004), [arXiv:cs/0304005](https://arxiv.org/abs/cs/0304005).
- G. Kuperberg, "Another subexponential-time quantum algorithm for the dihedral hidden subgroup problem", TQC 2013, [arXiv:1112.3333](https://arxiv.org/abs/1112.3333).
- M. Ettinger and P. Høyer, "On quantum algorithms for noncommutative hidden subgroups", *Advances in Applied Mathematics* 25 (2000).
