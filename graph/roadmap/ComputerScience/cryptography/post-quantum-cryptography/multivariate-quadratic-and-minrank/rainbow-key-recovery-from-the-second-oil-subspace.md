# Recovering an equivalent Rainbow key from the second oil subspace

Let $\mathcal P$ be a homogeneous two-layer Rainbow public map with parameters $(q,v_1,o_1,o_2)$, $n=v_1+o_1+o_2$, $m=o_1+o_2$, and secret flag
$\mathcal O_2\subset\mathcal O_1$, $W$ as on the page on [the two-layer map](rainbow-two-layer-central-map.md), and let $e_1,\dots,e_n$ be the standard basis of
$\mathbb F_q^n$. This page covers the final stage of the key-recovery attacks, in the order of the sources:

1. For one nonzero vector $o\in\mathcal O_2$, the span of $\mathcal P'(o,e_1),\dots,\mathcal P'(o,e_n)$ is contained in $W$, and it equals $W$ with
   overwhelming probability over the key.
2. Given $W$, change the output coordinates by an invertible linear map that sends $W$ to the span of the last $o_2$ coordinate vectors, and let
   $\mathcal P_1$ be the first $m-o_2$ components of the result. Then $\mathcal O_2$ is contained in the kernel of the linear map
   $y\mapsto\bigl(\mathcal P_1'(e_i,y)\bigr)_{i=1}^n$, and the source recovers $\mathcal O_2$ as this kernel. When $\mathcal O_2$ is known instead, $W$ is
   recovered as the span of the values $\mathcal P'(x,y)$ for $y\in\mathcal O_2$.
3. Given $\mathcal O_2$ and $W$, finding $\mathcal O_1$ reduces to an Oil-and-Vinegar problem with $n-o_2$ variables and $m-o_2$ equations. For the
   NIST Level I parameters it is balanced, and the sources solve it with the Kipnis–Shamir attack; for the Level III and V parameters, Beullens (2022)
   states that full key recovery seems out of reach, and that the attack then gives forgeries only.
4. When $\mathcal O_1$ is found as well, the flag $\mathcal O_2\subset\mathcal O_1$ and $W$ give an equivalent Rainbow secret key, which signs any message.

## Depends on

- [Two-layer Rainbow public map and its secret subspace flag](rainbow-two-layer-central-map.md)
- [Polar differential matrix of a quadratic map](polar-differential-matrix-of-quadratic-map.md)
- [Beullens's simple attack on two-layer Rainbow](rainbow-simple-attack.md)
- [Rectangular MinRank attack on two-layer Rainbow](rainbow-rectangular-minrank-attack.md)

## Proof depends on

- [Kipnis–Shamir invariant-subspace attack on balanced Oil-and-Vinegar](kipnis-shamir-attack-on-balanced-ov.md)
- [Vanishing of Oil-and-Vinegar polar matrices on the oil subspace](oil-subspace-vanishing-of-polar-form.md)

## Expansion

A good expansion first checks the four steps against Section 3 of Beullens (2022) and Section 5.3 of Beullens (2021), cited below, and finds the passage of
Beullens (2022) on the Level III and V parameters. It then states on separate pages:

- the inclusion of the span of the $\mathcal P'(o,e_i)$ in $W$ and the probability that it is all of $W$;
- the inclusion of $\mathcal O_2$ in the kernel of step 2, and when the two are equal;
- the reduced Oil-and-Vinegar map whose oil subspace gives $\mathcal O_1$, and the parameter sets for which the Kipnis–Shamir attack applies to it;
- what an equivalent key is, that is which maps $(S,\mathcal F,T)$ a flag determines, and why it signs.

## Sources

- W. Beullens, "Improved Cryptanalysis of UOV and Rainbow", *EUROCRYPT 2021*, LNCS 12696, Springer, 2021, Section 5.3 ([DOI 10.1007/978-3-030-77870-5_13](https://doi.org/10.1007/978-3-030-77870-5_13)) (not read; unverified).
- W. Beullens, "Breaking Rainbow Takes a Weekend on a Laptop", *CRYPTO 2022*, LNCS 13508, Springer, 2022, Sections 3–5, in particular Section 3 for the order of the steps ([DOI 10.1007/978-3-031-15979-4_16](https://doi.org/10.1007/978-3-031-15979-4_16)) (not read; unverified).
