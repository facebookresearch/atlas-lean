# Alon–Awerbuch–Azar–Buchbinder–Naor theorem: O(log m log n)-competitive online set cover

In the online Set Cover problem, where elements arrive one by one and must be covered irrevocably by sets from a known family, the deterministic competitive ratio is $O(\log m \log n)$ and is optimal up to a doubly-logarithmic factor, proved via an online fractional potential method and randomized rounding.

**Theorem (Alon, Awerbuch, Azar, Buchbinder, and Naor, 2003/2009).** Let $(U, \mathcal{S}, c)$ be a weighted Set Cover instance with $|U| = n$ elements, $|\mathcal{S}| = m$ sets, and nonnegative set costs $c : \mathcal{S} \to \mathbb{R}_{\ge 0}$, where an adversary reveals an unknown subset $U' \subseteq U$ of elements one at a time and an online algorithm must maintain a collection of chosen sets covering every revealed element without ever dropping a chosen set.

1. (**Upper bound**) There exists a deterministic online algorithm achieving competitive ratio $O\!\left(\log m \cdot \log n\right)$ against the offline optimum $\mathrm{OPT}(U')$.
2. (**Nearly matching lower bound**) For all nontrivial parameter ranges of $m$ and $n$, every deterministic online algorithm for unweighted online Set Cover has worst-case competitive ratio $\Omega\!\left(\frac{\log m \cdot \log n}{\log \log m + \log \log n}\right)$.

## Depends on

- [Online request-serving problem and competitive ratio](online-problem-and-competitive-ratio.md)

## Proof depends on

- [Potential functions certify competitiveness](potential-functions-certify-competitiveness.md)

## Expansion

Formalize the online Set Cover model and its fractional covering LP relaxation $\min \sum_{S \in \mathcal{S}} c(S) x_S$ subject to $\sum_{S \ni e} x_S \ge 1$ for every arrived element $e$. Prove the two-stage online primal-dual / derandomized rounding theorem: (1) maintain monotonically increasing fractional variables $x_S$ via multiplicative updates whenever an element $e$ arrives with $\sum_{S \ni e} x_S < 1$, proving the fractional solution is $O(\log m)$-competitive against the offline fractional optimum by dual fitting / weak duality; and (2) convert the fractional online solution to an integral online solution via randomized threshold rounding ($O(\log n)$ independent copies) and derandomize via a conditional-expectation potential function to obtain deterministic $O(\log m \log n)$ competitiveness. Establish the nearly matching deterministic lower bound via a binary-tree adversary.

## Sources

- N. Alon, B. Awerbuch, Y. Azar, N. Buchbinder, and J. Naor, "The online set cover problem", *SIAM Journal on Computing* 39(2) (2009), 361–370 (conference version: *STOC 2003*, 100–105).
