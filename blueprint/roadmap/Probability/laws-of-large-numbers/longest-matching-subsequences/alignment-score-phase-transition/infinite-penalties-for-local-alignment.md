# Local alignment with infinite penalties

Use two independent words with [i.i.d. letters from index 1](../iidletters.md) and a common law on a finite or countable alphabet. Put $p=\Pr(A_1=B_1)$ and assume $0<p<1$. Equal aligned letters score $1$. When the mismatch penalty is infinite, mismatching pairs are forbidden; when the deletion penalty is infinite, deleting a letter is forbidden. Take the maximum over allowed alignments, with value $-\infty$ if none is allowed. Write $S_t$ for the global score of two length-$t$ prefixes and $M_n$ for the local score over pairs of nonempty contiguous regions of the length-$n$ prefixes.

Arratia and Waterman's Theorem 1 includes the boundary of $[0,\infty]^2$: in the positive phase the local score divided by $n$ tends in probability to the growth constant $a$; in the negative phase the logarithmic window is the one in their equation (9). The rate in Theorem 2 is positive for $q>a$, including $q\ge0$ when $a<0$.

At $(\mu,\delta)=(\infty,0)$, maximizing the global score is exactly the longest-common-subsequence problem: only equal letters may be paired and deleting others costs nothing. The growth constant is then $a(\infty,0)$ for the chosen common law (the Chvátal–Sankoff constant for the uniform law on a fixed finite alphabet). At $(\infty,\infty)$, a global alignment is allowed precisely when the two length-$t$ words are identical. Thus for $0\le q\le1$ the probability of $S_t\ge qt$ is $p^t$, and for $q>1$ it is zero. The local score in this corner is the longest exact match with independently chosen starts when a match exists, and is $-\infty$ when no pair of letters agrees.

## Depends on

- [I.i.d. letters from index 1](../iidletters.md)
- [Is Alignment](is-alignment.md)
- [Window](window.md)
- [Longest Match](../longest-match-shifts/longest-match.md)

## Proof depends on

- [Azuma's inequality](../../../concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
- [Functions of disjoint blocks of independent random variables](../../../foundations/independent-events-and-random-variables/pi-systems-and-independence/independent-disjoint-blocks-functions.md)

## Informally uses

- [Longest common subsequence by dynamic programming](../../../../ComputerScience/dynamic-programming/longest-common-subsequence/longest-common-subsequence.md): the optimization problem obtained at $(\infty,0)$

## Expansion

Specify extended-score conventions without multiplying zero by infinity. Separate the case of one forbidden move from the case of two. Carry the boundary arguments in Lemma 1, the large-deviation argument or its direct replacement from Theorem 2, and the hypotheses and conclusions of Lemmas 2 and 3. Give the longest-common-subsequence and exact-match identities their own statements and distinguish a longest exact match of length zero from the maximization over nonempty windows with no feasible alignment.

## Sources

- R. Arratia and M. S. Waterman, [A phase transition for the score in matching random sequences allowing deletions](https://doi.org/10.1214/aoap/1177005208), *Ann. Appl. Probab.* **4** (1994), 200–225. See pp. 201 and 203 for the exact-match corner, Theorem 1 and the following remark (pp. 202–203) for the regimes, p. 204 for the longest-common-subsequence corner, and pp. 205–210 for Lemmas 1–3. Theorem 2 and its proof (pp. 210–212) use the increment bound $\min(2+4\delta,2+2\mu)$, finite when at most one penalty is infinite. The exact-match corner instead uses the direct probability $p^t$ (cf. the rate at $q=1$ on p. 206).
