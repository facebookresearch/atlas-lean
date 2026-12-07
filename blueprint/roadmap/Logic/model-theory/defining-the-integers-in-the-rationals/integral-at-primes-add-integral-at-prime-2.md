# A bound at the real place does not shrink the sum

For sets $\Delta_1, \Delta_2$ of primes
and any condition $P$,

$$\bigcap_{\ell \in \Delta_1} \mathbb{Z}_{(\ell)} +
  \Bigl(\bigcap_{\ell \in \Delta_2} \mathbb{Z}_{(\ell)} \cap
    \{t \mid P \Rightarrow t \in [-4, 4]\}\Bigr)
  = \bigcap_{\ell \in \Delta_1 \cap \Delta_2} \mathbb{Z}_{(\ell)}.$$

The proof: write $t = x + y$ by `Rat.integralAtPrimes_add_integralAtPrimes`; then
$t = (x + \lfloor y \rfloor) + (y - \lfloor y \rfloor)$ with $y - \lfloor y \rfloor \in [0, 1)$,
as integers are integral at every prime. This replaces the approximation at the real place.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Remark 8(a), p. 9: "For '⊇', assume $x \in \bigcap_{l \in \Delta_{a,b} \cap \Delta_{c,d}} \mathbb{Z}_{(l)}$. By approximation, there is $y \in \mathbb{Q}$ such that […]", in the case where one of the two summands is bounded at the real place.
