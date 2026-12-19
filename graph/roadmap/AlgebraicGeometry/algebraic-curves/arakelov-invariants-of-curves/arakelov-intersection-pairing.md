# Arakelov intersection pairing on an arithmetic surface

**Definition (Javanpeykar, §2.2, pp. 95–97).** Let $K$ be a number field with ring of integers $\mathcal O_K$, and put $S=\operatorname{Spec}\mathcal O_K$. An arithmetic surface over $S$ is a morphism $p:\mathcal X\to S$ with $\mathcal X$ integral and regular, such that $p$ is flat and projective of relative dimension one with geometrically connected fibres. Assume the generic fibre has positive genus. For each embedding $\sigma:K\hookrightarrow\mathbb C$, write $\mathcal X_\sigma$ for the compact Riemann surface associated to $\mathcal X\times_{\mathcal O_K,\sigma}\mathbb C$, $\mu_\sigma$ for its Arakelov form, and $F_\sigma$ for the formal fibre at infinity.

An Arakelov divisor is an expression $D=D_{\mathrm{fin}}+\sum_\sigma a_\sigma F_\sigma$, where $D_{\mathrm{fin}}$ is an ordinary divisor on $\mathcal X$ and $a_\sigma\in\mathbb R$ for each embedding $\sigma$. The principal Arakelov divisor of a nonzero rational function $f$ has ordinary part the divisor of $f$ on $\mathcal X$ and coefficient $-\int_{\mathcal X_\sigma}\log|f_\sigma|\,\mu_\sigma$ at $F_\sigma$, where $f_\sigma$ is the induced meromorphic function. The Arakelov divisor class group is the group of Arakelov divisors modulo principal Arakelov divisors. The Arakelov intersection pairing is the unique symmetric bilinear pairing on this class group with values in $\mathbb R$ satisfying the following rules.

For effective ordinary divisors $D,E$ with no common component, let $D_\sigma,E_\sigma$ be the divisors induced by $D,E$, respectively, on $\mathcal X_\sigma$. Then

$$
(D,E)=\sum_{s\in|S|}i_s(D,E)\log\#k(s)-\sum_\sigma\operatorname{gr}_{\mathcal X_\sigma}(D_\sigma,E_\sigma).
$$

Here $|S|$ is the set of closed points of $S$, $k(s)$ is the residue field at $s$, and $i_s(D,E)$ is the intersection multiplicity over $s$. The second sum uses the Arakelov–Green function on the induced divisors on the complex fibres. It vanishes if either divisor is vertical.

- If $D$ is horizontal of generic degree $n$, then $(D,F_\sigma)=n$ for each $\sigma$.
- For any two embeddings $\sigma,\tau$, one has $(F_\sigma,F_\tau)=0$.

An admissible line bundle on $\mathcal X$ is a line bundle $L$ equipped with an admissible Hermitian metric on its restriction to each $\mathcal X_\sigma$. Their class group consists of isometric isomorphism classes, with tensor product as the group operation. This group is isomorphic to the Arakelov divisor class group: the class of $D=D_{\mathrm{fin}}+\sum_\sigma a_\sigma F_\sigma$ maps to the class of $\mathcal O_{\mathcal X}(D_{\mathrm{fin}})$ with its Arakelov metric on each $\mathcal X_\sigma$ scaled by $e^{-a_\sigma}$. The isomorphism gives the intersection pairing on admissible line bundles.

## Depends on

- [Arakelov $(1,1)$-form and Arakelov–Green function](arakelov-green-function.md)

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §2.2, pp. 95–97 (divisors, pairing rules, and identification with admissible line bundles).
