# Negation of Erdős Problem 131, as a statement to prove

The statement that it is not the case that for every real $\varepsilon > 0$ there is a natural
number $N_0$ such that for every natural number $N \ge 1$ with $N \ge N_0$ there is a set
$S \subseteq \{1, \dots, N\}$ with $|S| > N^{1/2 - \varepsilon}$ that is divisor-sum-free, meaning
that no element $x \in S$ divides the sum of the elements of any nonempty subset of
$S \setminus \{x\}$.

Let $F(N)$ be the largest size of a divisor-sum-free subset of $\{1, \dots, N\}$. Pham and Zakharov
(arXiv:2410.14624) prove that the largest non-averaging subset of $\{1, \dots, N\}$ has size
$N^{1/4 + o(1)}$; erdosproblems.com/131 (checked 2026-10-22) notes that every divisor-sum-free set
is non-averaging, so that $F(N) \le N^{1/4 + o(1)}$, and records that this answers the question
negatively. The page also links a formal proof of $F(N) \le N^{1/5 + o(1)}$, which with Csaba's
$F(N) \gg N^{1/5}$ would give the order of growth.

## Sources

- H. T. Pham and D. Zakharov, Sharp bound for the Erdős-Straus non-averaging set problem, arXiv:2410.14624 (2024), https://arxiv.org/abs/2410.14624.
- T. F. Bloom, Erdős Problem #131, https://www.erdosproblems.com/131.
