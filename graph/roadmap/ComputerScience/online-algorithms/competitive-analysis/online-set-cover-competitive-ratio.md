# Alon–Awerbuch–Azar–Buchbinder–Naor theorem: O(log m log n)-competitive online set cover

In the online Set Cover problem, where elements arrive one by one and must be covered irrevocably by sets from a known family, the deterministic competitive ratio is $O(\log m \log n)$ and is optimal up to a doubly-logarithmic factor, proved via an online fractional potential method and derandomized rounding.

**Theorem (Alon, Awerbuch, Azar, Buchbinder, and Naor, 2003/2009, Sections 2–4, equations (7)–(8)).** Let $(U, \mathcal{S}, c)$ be a feasible weighted Set Cover instance with $|U| = n$ elements, $|\mathcal{S}| = m$ sets satisfying $\bigcup_{S \in \mathcal{S}} S = U$ (so every requestable element is coverable), and positive real set costs $c : \mathcal{S} \to \mathbb{R}_{> 0}$, where $(U, \mathcal{S}, c)$ is known in advance, an adversary reveals a nonempty subset $U' \subseteq U$ of elements one at a time, and an online algorithm irrevocably chooses sets to cover every revealed element. Here competitiveness is *strictly multiplicative* (no additive constant): an algorithm is $\alpha$-competitive if for every request sequence $U'$, its total real cost is at most $\alpha \cdot \mathrm{OPT}(U')$, where $\mathrm{OPT}(U')$ is the minimum real cost of an offline cover of $U'$.

1. (**Upper bound**) There exists a deterministic online algorithm with strictly multiplicative competitive ratio $O\!\left(\log m \cdot \log n\right)$ against $\mathrm{OPT}(U')$.
2. (**Nearly matching lower bound**) For every fixed $\delta > 0$ and all integers $m, n$ satisfying $\log_2 n \le m \le e^{n^{1/2 - \delta}}$, there exists a feasible unweighted ($c \equiv 1$) online Set Cover instance with $|U| = n$ and $|\mathcal{S}| = m$ on which every deterministic online algorithm has strictly multiplicative worst-case competitive ratio $\Omega\!\left(\frac{\log m \cdot \log n}{\log \log m + \log \log n}\right)$.

## Depends on

None: the feasible online Set Cover instance and strictly multiplicative competitive ratio for positive real costs are defined inline.

## Proof depends on

- [Weak duality for linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/weak-linear-programming-duality.md)

## Expansion

Add a planned prerequisite page for the fractional Set Cover LP relaxation $\min \sum_{S \in \mathcal{S}} c(S) x_S$ subject to $\sum_{S \ni e} x_S \ge 1$ for every arrived element $e$. Prove the two-stage online primal-dual / derandomized rounding theorem: (1) maintain monotonically increasing fractional weights $w_S$ via multiplicative updates whenever an element $e$ arrives with $\sum_{S \ni e} w_S < 1$, proving the fractional solution is $O(\log m)$-competitive against the offline fractional optimum by dual fitting and LP weak duality ([weak linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/weak-linear-programming-duality.md)); and (2) convert the fractional online solution to an integral online solution via a conditional-expectation potential function (derandomizing $O(\log n)$ independent randomized-rounding copies) to obtain deterministic $O(\log m \log n)$ competitiveness. Establish the nearly matching deterministic lower bound (Section 4) over $\log_2 n \le m \le e^{n^{1/2 - \delta}}$ via the paper's binary-tree / set-system adversary.

## Background

- [Online request-serving problem and competitive ratio](online-problem-and-competitive-ratio.md): general request-serving competitiveness allowing natural costs and an additive constant (which is omitted here, since an additive constant of $m$ trivializes fixed-instance unweighted lower bounds).

## Sources

- N. Alon, B. Awerbuch, Y. Azar, N. Buchbinder, and J. Naor, "The online set cover problem", *SIAM Journal on Computing* 39(2) (2009), 361–370, Sections 2–4, equations (7)–(8) (conference version: *STOC 2003*, 100–105).
