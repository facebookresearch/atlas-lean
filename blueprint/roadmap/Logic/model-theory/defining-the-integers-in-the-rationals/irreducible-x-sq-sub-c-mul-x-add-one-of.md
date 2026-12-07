# A $p$-adic integer trace with residue in $U_p$ gives an irreducible quadratic

Let $p$ be a
prime and let $s \in \mathbb{Z}_p$. If the residue $\operatorname{red}_p(s) \in \mathbb{F}_p$
(`PadicInt.toZMod`) lies in $U_p$, that is, $x^2 - \operatorname{red}_p(s)\, x + 1$ is irreducible
in $\mathbb{F}_p[x]$, then $x^2 - sx + 1$ is irreducible in $\mathbb{Q}_p[x]$.

The proof: a root $r \in \mathbb{Q}_p$ of $x^2 - sx + 1$ would satisfy
$\lVert r \rVert^2 = \lVert sr - 1 \rVert \le \max(\lVert r \rVert, 1)$, so $\lVert r \rVert \le 1$
and $r \in \mathbb{Z}_p$; then $\operatorname{red}_p(r)$ would be a root of
$x^2 - \operatorname{red}_p(s)\, x + 1$ in $\mathbb{F}_p$.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.1(ii), p. 3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "If $\operatorname{red}_p(s) \in U_p$, then $x^2 - sx + 1$ is irreducible over $\mathbb{Q}_p$", with $\operatorname{red}_p \colon \mathbb{Z}_p \to \mathbb{F}_p$ the reduction map and $U_p$ as in §2, p. 2.
