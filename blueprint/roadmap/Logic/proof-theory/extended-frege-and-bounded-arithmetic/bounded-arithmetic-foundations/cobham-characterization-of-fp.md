# Cobham's function-algebra characterization of polynomial time

The class $\mathrm{FP}$ of polynomial-time computable functions on $\mathbb{N}$ is the smallest class containing zero, projections, binary successors $s_0, s_1$, and the smash function $x \# y$, closed under composition and limited recursion on notation.

Define the *initial functions* on $\mathbb{N}$ to be the constant $0$, the coordinate projections $\pi^k_j(x_1, \dots, x_k) = x_j$ ($1 \le j \le k$), the binary successor functions $s_0(x) = 2x$ and $s_1(x) = 2x + 1$, and the smash function $x \# y = 2^{|x| \cdot |y|}$ where $|x| = \lceil \log_2(x+1) \rceil$. A class $\mathcal{F}$ of functions on $\mathbb{N}$ is closed under *limited recursion on notation* if whenever $g : \mathbb{N}^k \to \mathbb{N}$, $h_0, h_1 : \mathbb{N}^{k+2} \to \mathbb{N}$, and $b : \mathbb{N}^{k+1} \to \mathbb{N}$ all belong to $\mathcal{F}$, and $f : \mathbb{N}^{k+1} \to \mathbb{N}$ satisfies

$$
f(\bar{x}, 0) = g(\bar{x}), \qquad f(\bar{x}, s_i(y)) = h_i(\bar{x}, y, f(\bar{x}, y)) \quad (i \in \{0, 1\},\ s_i(y) > 0),
$$

together with the size bound $f(\bar{x}, y) \le b(\bar{x}, y)$ for all $\bar{x} \in \mathbb{N}^k$ and $y \in \mathbb{N}$, then $f \in \mathcal{F}$.

**Theorem (Cobham).** A total function $f : \mathbb{N}^k \to \mathbb{N}$ ($k \ge 1$) is computable in deterministic time polynomial in the binary lengths $|x_1|, \dots, |x_k|$ if and only if $f$ belongs to the smallest class $\mathcal{F}_{\mathrm{Cob}}$ containing the initial functions above and closed under composition and limited recursion on notation.

**Proof sketch.** Every initial function is computable in polynomial time, composition preserves polynomial time, and limited recursion on notation iterates $|y|$ steps while keeping intermediate values below the polynomial-length bound $|b(\bar{x}, y)|$ (which is polynomial because $b \in \mathcal{F}_{\mathrm{Cob}}$), so $\mathcal{F}_{\mathrm{Cob}} \subseteq \mathrm{FP}$. Conversely, given a deterministic Turing machine running in time $p(|\bar{x}|)$, a single polynomial-length term built from $\#$ bounds the running time and tape encoding, and limited recursion on notation over a padding argument of length $p(|\bar{x}|)$ simulates the machine step-by-step from initial configuration to final output.

## Depends on

- [Polynomial-time computability of a language](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

- [Polynomial-time computability of a language](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Sources

- A. Cobham, "The intrinsic computational difficulty of functions", in *Logic, Methodology and Philosophy of Science* (Y. Bar-Hillel, ed.), North-Holland, 1965, pp. 24–30 (function-algebra characterization of polynomial time via limited recursion on notation).
- S. A. Cook, "Feasibly constructive proofs and the propositional calculus", in *STOC 1975*, ACM, 1975, pp. 83–97, [doi:10.1145/800116.803756](https://doi.org/10.1145/800116.803756) (Section 2: Cobham's class and the equational theory $\mathrm{PV}$).
- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter VI, Section VI.2.2: Cobham's theorem).
