# Lovett–Meka constructive partial colouring

A Gaussian random walk constrained to the faces of a polytope finds, in randomized polynomial time, fractional partial colourings with prescribed discrepancy thresholds, giving a constructive proof of Spencer's O(√n) bound.

**Theorem (Lovett and Meka, 2015).** Let $n, m \ge 1$, $v_1, \dots, v_m \in \mathbb{R}^n$, $x_0 \in [-1, 1]^n$, $0 < \delta < 1$, and $c_1, \dots, c_m \ge 0$ with $\sum_{j=1}^m \exp(-c_j^2/16) \le n/16$. There is a randomized algorithm running in time $O((m+n)^3 \delta^{-2} \log(nm/\delta))$ (real arithmetic and sampling of standard Gaussians at unit cost) that with probability at least $0.1$ outputs $x \in [-1, 1]^n$ with $|\langle x - x_0, v_j \rangle| \le c_j \|v_j\|_2$ for every $j$ and $|x_i| \ge 1 - \delta$ for at least $n/2$ indices $i$.

Consequence: there is an absolute constant $K$ and a randomized polynomial-time algorithm that, for any $m \ge n \ge 1$ and sets $S_1, \dots, S_m \subseteq \{1, \dots, n\}$, outputs with probability at least $1/2$ a colouring $\chi \in \{-1, 1\}^n$ with $\max_j |\chi(S_j)| \le K\sqrt{n \ln(2m/n)}$; for $m = n$ this is $O(\sqrt{n})$.

## Expansion

Edge-Walk: start at $x_0$ in the polytope $\{x : |x_i| \le 1, |\langle x - x_0, v_j \rangle| \le c_j \|v_j\|\}$ and take small Gaussian steps; whenever a variable or discrepancy constraint is within $\delta$ of being tight, restrict later steps to the subspace orthogonal to it. A martingale tail bound for Gaussian increments shows that the expected number of discrepancy constraints that become nearly tight is small by the hypothesis on $\sum_j e^{-c_j^2/16}$, while the growth of $\|x\|^2$ forces at least $n/2$ variable constraints to become nearly tight after $O(\delta^{-2})$ steps.

From the lemma to colourings. In phase $k$ let $F_k$ be the coordinates with $|x_i| < 1 - \delta$, $n_k = |F_k| \le n 2^{-k}$, and apply the lemma in $\mathbb{R}^{F_k}$ to the vectors $\mathbf{1}_{S_j \cap F_k}$ with $c_j = 4\sqrt{\ln(16m/n_k)}$, so that $\sum_j e^{-c_j^2/16} = n_k/16$; other coordinates stay frozen. Set $j$ moves by at most $c_j \sqrt{n_k} \le 4\sqrt{n 2^{-k} \ln(16m 2^k/n)}$, and the sum over phases is $O(\sqrt{n \ln(2m/n)})$. With $\delta = 1/n$, rounding each frozen $x_i$ to its sign changes every $x(S_j)$ by at most $\delta n = 1$. Each phase succeeds with probability at least $0.1$ and its two conclusions can be checked, so repeating until success gives expected polynomial time and, by Markov's inequality, success probability $1/2$ within a polynomial time budget.

Key unstated prerequisites needed before this node is ready for formalization:

- Gaussian tail bounds and a martingale tail bound for Gaussian increments
- Orthogonal projection onto the subspace avoiding nearly tight constraints
- Phase iteration with quantitative rounding of near-sign coordinates

## Depends on

- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)

## Proof depends on

- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)
- [Standard Gaussian upper tail](../../../../Probability/concentration-inequalities/convex-comparison-under-sub-gaussian-tails/standard-normal-tail.md)

## Sources

- S. Lovett and R. Meka, "Constructive discrepancy minimization by walking on the edges", *SIAM Journal on Computing* 44(5) (2015), 1573–1582, [https://doi.org/10.1137/130929400](https://doi.org/10.1137/130929400) (introduction: restatement of Spencer's theorem with constant 6 for m = n, the main partial colouring lemma, and the entropy-method partial colouring lemma as formulated by Matoušek).
