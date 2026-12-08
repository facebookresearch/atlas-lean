# In a split quaternion algebra every monic quadratic is a reduced characteristic polynomial

**In a split quaternion algebra every monic quadratic is a reduced characteristic
polynomial.** Let $a, b$ be elements of a field $K$ such that `ℍ[K,a,b]` is isomorphic to the
matrix algebra $M_2(K)$. Then every monic $f \in K[x]$ of degree $2$ is the reduced characteristic
polynomial $x^2 - \operatorname{trd}(\alpha)\, x + \operatorname{nrd}(\alpha)$ of some
$\alpha \in$ `ℍ[K,a,b]`.

The proof: for $f = x^2 + c_1 x + c_0$, the companion matrix
$C = \begin{pmatrix} 0 & -c_0 \\ 1 & -c_1 \end{pmatrix}$ satisfies $f(C) = 0$ and is not scalar, so
its preimage $\alpha$ lies outside $K$ and $f(\alpha) = 0$; then $f$ is the reduced characteristic
polynomial of $\alpha$ (`QuaternionAlgebra.eq_reducedCharpoly_of_aeval_eq_zero`).

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.1(i), p. 3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "If $p \notin \Delta_{a,b}$, then $H_{a,b} \otimes \mathbb{Q}_p \simeq M_2(\mathbb{Q}_p)$, and any monic quadratic polynomial is a characteristic polynomial." The source states this over $\mathbb{Q}_p$; it holds over every field.
