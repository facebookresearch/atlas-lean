# $S_{a,b}(\mathbb{Q}_p) \subseteq \mathbb{Z}_p$ at a ramified prime

Let
$a, b \in \mathbb{Q}^\times$ and let $p \in \Delta_{a,b}$. Then every reduced trace of an element of
reduced norm $1$ of $H_{a,b} \otimes \mathbb{Q}_p$ is a $p$-adic integer.

The proof: for $s \notin \mathbb{Z}_p$, the polynomial $x^2 - sx + 1$ has a root in $\mathbb{Q}_p$
(`Padic.exists_eq_mul_X_sub_C_of_one_lt_norm`), so it is not irreducible, and it is not
$(x - r)^2$, since $r^2 = 1$ would give $\lVert s \rVert = \lVert 2r \rVert \le 1$. By
`Rat.exists_reducedCharpoly_eq_iff_of_mem_quaternionRamifiedPrimes` it is then not a reduced
characteristic polynomial.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, Lemma 2.1(ii) and its proof, pp. 2–3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "If $p \in \Delta_{a,b}$, then $\operatorname{red}_p^{-1}(U_p) \subseteq S_{a,b}(\mathbb{Q}_p) \subseteq \mathbb{Z}_p$", and "If $s \in \mathbb{Q}_p - \mathbb{Z}_p$, then $x^2 - sx + 1$ is a product of two distinct factors, by the theory of Newton polygons."
