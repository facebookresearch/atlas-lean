# $\operatorname{red}_p^{-1}(U_p) \subseteq S_{a,b}(\mathbb{Q}_p)$ at a ramified prime

Let
$a, b \in \mathbb{Q}^\times$, let $p \in \Delta_{a,b}$, and let $s \in \mathbb{Z}_p$ have residue
$\operatorname{red}_p(s) \in U_p$, the set of $t \in \mathbb{F}_p$ with $x^2 - tx + 1$ irreducible.
Then $s \in S_{a,b}(\mathbb{Q}_p)$: it is the reduced trace of an element of reduced norm $1$ of
$H_{a,b} \otimes \mathbb{Q}_p$.

The proof: $x^2 - sx + 1$ is irreducible over $\mathbb{Q}_p$
(`Padic.irreducible_X_sq_sub_C_mul_X_add_one_of_toZMod_mem`), hence a reduced characteristic
polynomial (`Rat.exists_reducedCharpoly_eq_iff_of_mem_quaternionRamifiedPrimes`).

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, Lemma 2.1(ii) and its proof, pp. 2–3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "If $p \in \Delta_{a,b}$, then $\operatorname{red}_p^{-1}(U_p) \subseteq S_{a,b}(\mathbb{Q}_p) \subseteq \mathbb{Z}_p$", and "If $\operatorname{red}_p(s) \in U_p$, then $x^2 - sx + 1$ is irreducible over $\mathbb{Q}_p$."
