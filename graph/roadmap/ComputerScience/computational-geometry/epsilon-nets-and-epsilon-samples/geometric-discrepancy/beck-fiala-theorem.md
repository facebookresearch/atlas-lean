# Beck–Fiala theorem

If every element of a finite ground set lies in at most t sets of a family, the family has discrepancy at most 2t − 1, regardless of the numbers of sets and elements; the bound comes from an iterated linear-algebra rounding argument.

**Theorem (Beck and Fiala, 1981).** For a finite set $X$ and a family $\mathcal{S}$ of subsets of $X$, write $\chi(S) = \sum_{x \in S} \chi(x)$ for $\chi : X \to \{-1, +1\}$; the *discrepancy* is $\mathrm{disc}(\mathcal{S}) = \min_{\chi} \max_{S \in \mathcal{S}} |\chi(S)|$, with the maximum over an empty family taken to be $0$ (this is the discrepancy of the incidence matrix whose rows are the sets). Let $t \ge 1$ be an integer, $X$ a finite set and $\mathcal{S}$ a (possibly empty) family of subsets of $X$ such that every $x \in X$ lies in at most $t$ members of $\mathcal{S}$. Then $\mathrm{disc}(\mathcal{S}) \le 2t - 1$. More precisely, for every $\beta \in [-1, 1]^X$ there is $\chi \in \{-1, 1\}^X$ with $\bigl|\sum_{x \in S} (\chi(x) - \beta(x))\bigr| < 2t$ for every $S \in \mathcal{S}$; with $\beta = 0$ the integer $\chi(S)$ then satisfies $|\chi(S)| \le 2t - 1$.

This is the historical bound valid for every $t \ge 1$; for $t = 1$ it is attained by a single one-element set. Later work sharpened the constant (to $2t - 3$ for $t \ge 3$ by Bednarchak and Helm, and to $2t - \log^* t$ for all sufficiently large $t$ by Bukh), and the Beck–Fiala conjecture that $O(\sqrt{t})$ suffices is a separate statement not used here.

## Expansion

Iterated rounding. Keep $x \in [-1, 1]^X$, initially $x = \beta$; call $j$ *floating* if $|x_j| < 1$ (fixed coordinates never change again) and call $S$ *active* if it contains more than $t$ floating elements. Double counting the incidences between active sets and floating elements gives $(t+1) \cdot \#\text{active} \le t \cdot \#\text{floating}$, so there are fewer active sets than floating elements. Hence the homogeneous system $\sum_{j \in S, \, j \text{ floating}} y_j = 0$ (one equation per active set), in the floating unknowns, has a nonzero solution $y$; move $x$ to $x + \lambda y$ with the largest $\lambda$ keeping $x \in [-1, 1]^X$, which fixes at least one more coordinate and preserves the sums of active sets. After at most $|X|$ steps every coordinate is $\pm 1$; call the result $\chi$.

For $S \in \mathcal{S}$, until the first moment $S$ is not active its sum equals $\sum_{x \in S} \beta(x)$. At that moment at most $t$ of its elements float, each with a value in $(-1, 1)$, and each ends at $\pm 1$, a change of less than $2$; the other elements are already fixed. Hence $|\sum_{x \in S}(\chi(x) - \beta(x))| < 2t$. For an empty family the discrepancy is $0 \le 2t - 1$.

Key unstated prerequisites needed before this node is ready for formalization:

- A homogeneous linear system with fewer equations than unknowns has a nonzero solution
- Double counting of element–set incidences in a family of maximum degree $t$
- Integrality of $\chi(S)$ for $\pm1$ colourings

## Depends on

- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)

## Proof depends on

- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)

## Sources

- J. Beck and T. Fiala, ""Integer-making" theorems", *Discrete Applied Mathematics* 3(1) (1981), 1–8, [https://doi.org/10.1016/0166-218x(81)90022-6](https://doi.org/10.1016/0166-218x%2881%2990022-6) (main theorem: the integer-making theorem for families of maximum degree t).
- N. Bansal, "Constructive algorithms for discrepancy minimization", *Proceedings of the 51st IEEE Symposium on Foundations of Computer Science* (FOCS 2010), 3–10, [https://doi.org/10.1109/focs.2010.7](https://doi.org/10.1109/focs.2010.7) (Theorems 1.1 and 1.2; Sections 1.1–1.2 restate Spencer's and Beck–Fiala's bounds).
- B. Bukh, "An improvement of the Beck–Fiala theorem", *Combinatorics, Probability and Computing* 25(3) (2016), 380–398, [https://doi.org/10.1017/S0963548315000140](https://doi.org/10.1017/S0963548315000140) (main theorem: the bound 2t − log* t for all sufficiently large t).
