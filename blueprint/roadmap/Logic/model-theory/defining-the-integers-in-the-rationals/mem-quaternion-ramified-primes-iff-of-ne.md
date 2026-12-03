# Koenigsmann's Observation 5 at an odd prime

Let $a, b \in \mathbb{Q}^\times$ and let
$p \neq 2$ be a prime. Then $p \in \Delta_{a,b}$, that is, $H_{a,b} \otimes \mathbb{Q}_p$ does not
split, if and only if one of the following holds:

* $v_p(a)$ is odd, $v_p(b)$ is even, and the residue of $b p^{-v_p(b)}$ is not a square mod $p$;
* $v_p(a)$ is even, $v_p(b)$ is odd, and the residue of $a p^{-v_p(a)}$ is not a square mod $p$;
* $v_p(a)$ and $v_p(b)$ are odd, and the residue of $-ab p^{-v_p(ab)}$ is not a square mod $p$.

The residues are `Rat.residueUnitPart`, which is nonzero for a nonzero argument; a nonzero residue
is a non-square exactly when its Legendre symbol is $-1$, which is the source's formulation. In the
third case $-ab p^{-v_p(-ab)} = -ab p^{-v_p(ab)}$. The proof applies Serre's formula
(`padicHilbertSymbol.eq_formula_of_ne_two`), after rewriting $(a, b)_p = (a, -ab)_p$ by
bilinearity and $(a, -a)_p = 1$ in the third case.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Observation 5, p. 4: "for $2 \neq p \in \mathbb{P}$: $v_p(a)$ is odd, $v_p(b)$ is even, and $\left(\frac{b p^{-v_p(b)}}{p}\right) = -1$, or $v_p(a)$ is even, $v_p(b)$ is odd, and $\left(\frac{a p^{-v_p(a)}}{p}\right) = -1$ or $v_p(a)$ is odd, $v_p(b)$ is odd, and $\left(\frac{-ab p^{-v_p(ab)}}{p}\right) = -1$", and its proof, p. 5.
