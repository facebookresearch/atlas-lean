# Secondary structures on a uniform sequence

For natural numbers `m` and `n` and a finite
set `P` of pairs of natural numbers, `P` is a secondary structure on `List.replicate n ()` with
every pair allowed and minimum hairpin `m` if and only if every pair $(i, j) \in P$ satisfies
$i + m < j < n$, distinct pairs of `P` share no position, and no two pairs
$(i, j), (k, l) \in P$ satisfy $i < k < j < l$.

## Sources

- R. Nussinov, G. Pieczenik, J. R. Griggs and D. J. Kleitman, *Algorithms for loop matchings*, SIAM J. Appl. Math. 35 (1978), 68–82; Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1.
