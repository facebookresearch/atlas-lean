# A rational number prime to $p$ is a $p$-adic unit

Let $p$ be a prime and let
$q \in \mathbb{Q}$ with $p$ dividing neither the numerator nor the denominator of $q$, stated as
$p \nmid |\mathrm{num}(q)| \cdot \mathrm{den}(q)$. Then $|q|_p = 1$ in $\mathbb{Q}_p$.

The numerator is a $p$-adic integer of norm $1$ (`Padic.norm_intCast_lt_one_iff`), and so is the
denominator (`Padic.norm_natCast_eq_one_iff`).
