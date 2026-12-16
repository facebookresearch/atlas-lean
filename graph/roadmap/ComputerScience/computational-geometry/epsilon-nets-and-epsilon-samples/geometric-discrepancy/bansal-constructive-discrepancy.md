# Bansal's constructive discrepancy minimization

A random walk guided by semidefinite programs finds in randomized polynomial time colourings of n sets on n points with discrepancy O(√n), of m ≥ n sets with O(√n · log(2m/n)), and of degree-t systems with O(√t log n).

**Theorem (Bansal, 2010).** For a finite set $X$ and a family $\mathcal{S}$ of subsets of $X$, write $\chi(S) = \sum_{x \in S} \chi(x)$ for $\chi : X \to \{-1, +1\}$; the *discrepancy* is $\mathrm{disc}(\mathcal{S}) = \min_{\chi} \max_{S \in \mathcal{S}} |\chi(S)|$, with the maximum over an empty family taken to be $0$ (this is the discrepancy of the incidence matrix whose rows are the sets). There are an absolute constant $K$ and randomized algorithms running in time polynomial in $n$ and $m$ such that: (i) given $m \ge n \ge 2$ and sets $S_1, \dots, S_m \subseteq \{1, \dots, n\}$, the first algorithm outputs a colouring $\chi$ which, with probability at least $1/(1 + \log_2 m)$, satisfies $\max_j |\chi(S_j)| \le K \sqrt{n} \, \ln(2m/n)$; for $m = n$ this is $O(\sqrt{n})$; (ii) given $n \ge 2$ and a family of subsets of $\{1, \dots, n\}$ in which every element lies in at most $t \ge 1$ sets, the second algorithm outputs a colouring which, with probability at least $1/n$, has discrepancy at most $K\sqrt{t}\, \ln n$.

The bound in (i) carries the factor $\ln(2m/n)$, not its square root: for $m \gg n$ it is weaker than Spencer's existential $O(\sqrt{n \ln(2m/n)})$. Because the discrepancy of a colouring can be computed in time linear in the input, repeating each algorithm until the bound is verified gives Las Vegas algorithms with expected polynomial running time; stopping after $c(1 + \log_2 m) \ln n$ (respectively $c\, n \ln n$) independent runs gives failure probability at most $n^{-c}$.

## Expansion

The algorithm runs a random walk on fractional colourings $x \in [-1, 1]^n$ starting at $0$. At each step it solves a semidefinite programme over the alive coordinates: find vectors $u_i$ with $\|u_i\|^2 = 1$ and $\|\sum_{i \in S_j} u_i\|^2 \le \Delta_j^2$ for every set; feasibility follows from Spencer's partial colouring theorem (leaf on six standard deviations), whose $\{-1, 0, 1\}$ partial colouring yields a feasible solution after rescaling. A random Gaussian vector $g$ gives the update $x_i \leftarrow x_i + \gamma \langle g, u_i \rangle$; coordinates reaching $\pm 1$ are frozen. The increment of each $x(S_j)$ is Gaussian with variance at most $\gamma^2 \Delta_j^2$, so a martingale tail bound controls the accumulated discrepancy, while the energy $\sum_i x_i^2$ grows steadily and freezes a constant fraction of coordinates per phase; $O(\log n)$ phases colour everything.

For the degree-$t$ bound the SDP constraints are imposed only on sets whose current discrepancy is close to a threshold, and the same martingale analysis gives $O(\sqrt{t \log n})$ per phase over $O(\log n)$ phases with a final union bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Spencer's partial colouring theorem, used as an SDP feasibility certificate
- Polynomial-time solvability of semidefinite programmes to inverse-polynomial accuracy
- Martingale tail bounds for sums of bounded-variance Gaussian increments

## Depends on

- [Spencer's six standard deviations theorem](spencer-six-standard-deviations.md)
- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)

## Proof depends on

- [Spencer's six standard deviations theorem](spencer-six-standard-deviations.md)
- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)
- [Azuma's inequality](../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)

## Sources

- N. Bansal, "Constructive algorithms for discrepancy minimization", *Proceedings of the 51st IEEE Symposium on Foundations of Computer Science* (FOCS 2010), 3–10, [https://doi.org/10.1109/focs.2010.7](https://doi.org/10.1109/focs.2010.7) (Theorems 1.1 and 1.2; Sections 1.1–1.2 restate Spencer's and Beck–Fiala's bounds).
