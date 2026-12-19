# Constant-Factor Approximation for the General Santa Claus Problem

Does there exist a polynomial-time constant-factor approximation algorithm for max-min fair allocation of indivisible goods when each agent values each good arbitrarily? The best known polynomial-time guarantees are $O(n^{\varepsilon})$ for every fixed $\varepsilon>0$, while only factor $2$ is known to be NP-hard.

An instance consists of a finite set $A$ of $k\ge1$ agents, a finite set $G$ of $n$ goods, and values $v_i(j)\in\mathbb{Z}_{\ge0}$ for every agent $i$ and good $j$. An allocation is a partition of $G$ into sets $(S_i)_{i\in A}$, some possibly empty, and its value is

$$
\mathrm{val}(S)=\min_{i\in A}\ \sum_{j\in S_i}v_i(j).
$$

Let $\mathrm{OPT}$ be the largest value of an allocation. A deterministic $\alpha$-approximation algorithm ($\alpha\ge1$) outputs, in time polynomial in the input length, an allocation of value at least $\mathrm{OPT}/\alpha$ on every instance. A randomized $\alpha$-approximation algorithm runs in polynomial time on every input and every coin sequence and outputs such an allocation with probability at least $2/3$ on every instance. The question: is there a constant $\alpha$ and a polynomial-time deterministic or randomized $\alpha$-approximation algorithm for this general problem? A negative answer means that no such algorithm exists for any constant $\alpha$. A separate and stronger negative resolution would be NP-hardness of $\alpha$-approximation for every constant $\alpha$; that implies the nonexistence of deterministic algorithms only under P $\neq$ NP, and of randomized ones only under NP $\not\subseteq$ BPP, and the nonexistence does not imply NP-hardness.

The restricted special case, where $v_i(j)\in\{0,p_j\}$ for a value $p_j$ depending only on the good, is excluded from the question: constant factors are known there.

## What would settle it

A polynomial-time $O(1)$-approximation for general valuations would answer the question positively. A hardness reduction ruling out every constant factor, or any factor larger than $2$, under a standard assumption would answer it negatively or make progress.

## Status

As of 2026-12-12, Chakrabarty, Chuzhoy and Khanna leave the gap between their algorithm and the constant hardness open in the version cited; this page does not certify its present status. They give an $O(n^{\varepsilon})$-approximation in time $n^{O(1/\varepsilon)}$ for every fixed $\varepsilon>0$, which yields a polylogarithmic factor in quasi-polynomial time. Bezáková and Dani prove that approximation within a factor below $2$ is NP-hard. For the restricted case, Bansal and Sviridenko introduce the configuration LP and obtain an $O(\log\log k/\log\log\log k)$ factor, later work of Feige and of Asadpour, Feige and Saberi bounds the configuration-LP gap by a constant, and Annamalai, Kalaitzis and Svensson give a polynomial-time constant-factor algorithm. The [SANTA CLAUS decision problem](../../../../TheoryOfComputation/np-completeness/number-and-packing-problems/santa-claus-problem-max-min-fair-allocation/santa-claus-dec.md) is stated on another page.

## Depends on

- [Instances of SANTA CLAUS (MAX-MIN FAIR ALLOCATION)](../../../../TheoryOfComputation/np-completeness/number-and-packing-problems/santa-claus-problem-max-min-fair-allocation/santa-claus-instance.md)
- [Value `vᵢ(j)` of good `j` for agent `i` in SANTA CLAUS (MAX-MIN FAIR ALLOCATION)](../../../../TheoryOfComputation/np-completeness/number-and-packing-problems/santa-claus-problem-max-min-fair-allocation/value.md)

## Proof depends on

None.

## Sources

- D. Chakrabarty, J. Chuzhoy and S. Khanna, "On allocating goods to maximize fairness", Proceedings of the 50th IEEE Symposium on Foundations of Computer Science (FOCS 2009); arXiv:0901.0205v1, [https://arxiv.org/abs/0901.0205v1](https://arxiv.org/abs/0901.0205v1).
- N. Bansal and M. Sviridenko, "The Santa Claus problem", Proceedings of the 38th ACM Symposium on Theory of Computing (STOC 2006).
- I. Bezáková and V. Dani, "Allocating indivisible goods", ACM SIGecom Exchanges 5(3) (2005).
- C. Annamalai, C. Kalaitzis and O. Svensson, "Combinatorial algorithm for restricted max-min fair allocation", ACM Transactions on Algorithms (2017).
