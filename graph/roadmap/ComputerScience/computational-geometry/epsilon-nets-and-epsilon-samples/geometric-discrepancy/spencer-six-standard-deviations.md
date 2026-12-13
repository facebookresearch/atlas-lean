# Spencer's six standard deviations theorem

Every family of n subsets of an n-element set has a 2-colouring of discrepancy at most 6 times the square root of n, and m ≥ n sets on n points have discrepancy O(√(n log(2m/n))), beating random colourings by a logarithmic factor.

**Theorem (Spencer, 1985).** For a finite set $X$ and a family $\mathcal{S}$ of subsets of $X$, write $\chi(S) = \sum_{x \in S} \chi(x)$ for $\chi : X \to \{-1, +1\}$; the *discrepancy* is $\mathrm{disc}(\mathcal{S}) = \min_{\chi} \max_{S \in \mathcal{S}} |\chi(S)|$, with the maximum over an empty family taken to be $0$ (this is the discrepancy of the incidence matrix whose rows are the sets). (i) For every $n \ge 1$ and every family $\mathcal{S}$ of at most $n$ subsets of an $n$-element set, $\mathrm{disc}(\mathcal{S}) \le 6\sqrt{n}$. (ii) There is an absolute constant $K$ such that for all integers $m \ge n \ge 1$ every family of $m$ subsets of an $n$-element set has discrepancy at most $K\sqrt{n \ln(2m/n)}$. (iii) Every family of $n \ge 1$ subsets of an arbitrary finite set has discrepancy at most $K\sqrt{n}$.

The constant $6$ in (i) is Spencer's numerical value for $m = n$, as restated by Bansal (2010, §1.1) and Lovett–Meka (2015, Theorem 1); the sketch below proves only the $O(\sqrt{n})$ and $O(\sqrt{n\ln(2m/n)})$ forms and does not reproduce that optimization. For $n \le 36$, (i) is trivial because $\mathrm{disc} \le n \le 6\sqrt{n}$.

## Expansion

Partial colouring lemma (entropy method; as formulated by Matoušek and restated by Lovett–Meka): if $\Delta_S > 0$ satisfy $\sum_{S} g(\Delta_S/\sqrt{|S|}) \le |U|/5$ over the nonempty sets $S \subseteq U$, with $g(\lambda) = K_0 e^{-\lambda^2/9}$ for $\lambda > 0.1$ and $K_0 \ln(1/\lambda)$ for $\lambda \le 0.1$, then some $\chi \in \{-1, 0, 1\}^U$ is nonzero on at least $|U|/2$ points and has $|\chi(S)| \le \Delta_S$ for all $S$. Its proof: under a uniform random colouring, the rounded values $\mathrm{round}(\chi(S)/(2\Delta_S))$ have total entropy at most $|U|/5$ by a Chernoff bound, so some value class contains $2^{4|U|/5}$ colourings; two of them differ in a constant fraction of coordinates (Kleitman's diameter theorem), and half their difference is the partial colouring.

Iteration for (ii) (and (i) with $m = n$). Let $U_k$ be the uncoloured points, $n_k = |U_k| \le n 2^{-k}$. Apply the lemma to the traces $S \cap U_k$ with $\Delta_S = \lambda_k \sqrt{n_k}$, $\lambda_k^2 = 9 \ln(5K_0 m/n_k)$; since $|S \cap U_k| \le n_k$ and $g$ is nonincreasing, $\sum_S g \le m K_0 e^{-\lambda_k^2/9} = n_k/5$. Summing over phases, $\sum_k 3\sqrt{n 2^{-k} \ln(5K_0 m 2^k/n)} = O(\sqrt{n \ln(2m/n)})$, and the last $O(1)$ points add $O(1)$. For (iii) one first reduces the ground set to at most $n$ fractional coordinates by linear algebra (a basic solution keeps the $n$ set sums fixed) and then applies the same scheme.

Key unstated prerequisites needed before this node is ready for formalization:

- The entropy-method partial colouring lemma, with Kleitman's diameter theorem or a Hamming-ball volume bound
- Chernoff–Hoeffding tail bounds for the entropy of rounded discrepancies
- Iterated partial colouring with geometrically shrinking uncoloured sets

## Depends on

- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)

## Proof depends on

- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)
- [Two-sided Hoeffding inequality for Bernoulli sums](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/hoeffding-bernoulli-sum-abs-tail.md)
- [Partial binomial sums are at most $(eD/r)^r$](../../../../Combinatorics/binomial-coefficients/binomial-sums/bounds-on-partial-sums-of-binomial-coefficients/sum-choose-le-exp-mul-div-pow.md)

## Sources

- J. Spencer, "Six standard deviations suffice", *Transactions of the American Mathematical Society* 289(2) (1985), 679–706, [https://doi.org/10.1090/s0002-9947-1985-0784009-0](https://doi.org/10.1090/s0002-9947-1985-0784009-0) (main theorem, stated in the abstract: discrepancy K√n for n sets on n elements, extended to n sets of arbitrary size).
- S. Lovett and R. Meka, "Constructive discrepancy minimization by walking on the edges", *SIAM Journal on Computing* 44(5) (2015), 1573–1582, [https://doi.org/10.1137/130929400](https://doi.org/10.1137/130929400) (introduction: restatement of Spencer's theorem with constant 6 for m = n, the main partial colouring lemma, and the entropy-method partial colouring lemma as formulated by Matoušek).
- N. Bansal, "Constructive algorithms for discrepancy minimization", *Proceedings of the 51st IEEE Symposium on Foundations of Computer Science* (FOCS 2010), 3–10, [https://doi.org/10.1109/focs.2010.7](https://doi.org/10.1109/focs.2010.7) (Theorems 1.1 and 1.2; Sections 1.1–1.2 restate Spencer's and Beck–Fiala's bounds).
