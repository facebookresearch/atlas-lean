# Fact (e): $S_{a,b} = \mathbb{Q} \cap \bigcap_{p \in \Delta_{a,b}} S_{a,b}(\mathbb{Q}_p)$

Let $a, b \in \mathbb{Q}^\times$ and $s \in \mathbb{Q}$. Then $s \in S_{a,b}$ if and only if
$s \in S_{a,b}(\mathbb{Q}_p)$ for every prime $p \in \Delta_{a,b}$ (`Rat.quaternionRamifiedPrimes`)
and, when $\infty \in \Delta_{a,b}$, that is, $a < 0$ and $b < 0$
(`Rat.top_mem_quaternionNonsplitPlaces_iff`), $s \in S_{a,b}(\mathbb{R}) = [-2, 2]$.

The places outside $\Delta_{a,b}$ impose nothing: there $S_{a,b}(\mathbb{Q}_p) = \mathbb{Q}_p$
(`Rat.reducedTraceSet_padic_eq_univ_of_not_mem_quaternionRamifiedPrimes`, Fact (a)) and
$S_{a,b}(\mathbb{R}) = \mathbb{R}$ (`QuaternionAlgebra.reducedTraceSet_real_eq_univ`, Fact (c)).

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, Fact (e), p. 5: "$S_{a,b}(\mathbb{Q}) = \mathbb{Q} \cap \bigcap_{p \in \Delta_{a,b}} S_{a,b}(\mathbb{Q}_p)$", and p. 6: "(e) is a special case of the Hasse-Minkowski local-global principle for representing rationals by quadratic forms."
