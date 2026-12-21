# Liouville's structure theorem for elementary antiderivatives

If an element $f$ of a differential field $(F, D)$ of characteristic $0$ has an antiderivative in an elementary extension $(E, D)$ with the same constant field $C_E = C_F$, then $f = D(v_0) + \sum_{i=1}^m c_i D(u_i)/u_i$ with $v_0 \in F$, $c_i \in C_F$, and $u_i \in F^\times$.

Let $(F, D)$ be a differential field of characteristic $0$ with constant field $C = C_F = \ker(D)$. Suppose $f \in F$ has an antiderivative $g$ ($D(g) = f$) in an elementary differential extension $(E, D) \supseteq (F, D)$ having the same field of constants $C_E = C$.

**Liouville's Theorem (Liouville 1835; Rosenlicht 1968):** There exist an element $v_0 \in F$, finitely many constants $c_1, \dots, c_m \in C$, and finitely many nonzero elements $u_1, \dots, u_m \in F^\times$ such that

$$
f = D(v_0) + \sum_{i=1}^{m} c_i\, \frac{D(u_i)}{u_i}
$$

holds in $F$. More generally (strong Liouville theorem, Bronstein 2005, Theorem 5.5.3), if $C_E$ is an algebraic extension of $C$, the same representation holds with $v_0 \in F$, $c_1, \dots, c_m \in \overline{C}$, and $u_1, \dots, u_m \in (\overline{C} F)^\times$.

## Expansion

To formalize Liouville's theorem following Rosenlicht (1968) and Bronstein (2005), §5.5, expand this node into four lemmas:

1. **Trace reduction for finite algebraic extensions:** If $F \subset F(\theta)$ is finite algebraic with $D$ extended uniquely to $F(\theta)$ and $f \in F$ has a Liouville representation in $F(\theta)$, applying the field trace $\operatorname{Tr}_{F(\theta)/F}$ and norm $N_{F(\theta)/F}$ descends the representation to $F$.
2. **Transcendental logarithmic descent:** If $\theta$ is transcendental over $F$ with $D(\theta) = D(u)/u$ ($u \in F^\times$) and $C_{F(\theta)} = C_F$, show via partial fractions in $F(\theta)$ that any representation $f = D(v_0) + \sum c_i D(u_i)/u_i$ in $F(\theta)$ forces $v_0 = a \theta + b$ ($a \in C_F$, $b \in F$) and $u_i \in F^\times$, descending to $F$.
3. **Transcendental exponential descent:** If $\theta$ is transcendental over $F$ with $D(\theta) = \theta D(u)$ ($u \in F$) and $C_{F(\theta)} = C_F$, show via Laurent partial fractions in $F[\theta, \theta^{-1}]$ that $v_0 \in F$ and each $u_i$ is a power of $\theta$ times an element of $F^\times$, descending to $F$.
4. **Tower induction:** Combine steps 1–3 by induction on the height $m$ of the elementary tower $F = F_0 \subset \cdots \subset F_m = E$.

## Depends on

- [The algebraic logarithmic derivative](../../../FieldTheory/transcendental-extensions/differential-fields-and-logarithmic-derivatives/logarithmic-derivative.md)
- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Proof depends on

- [A derivation extends uniquely to a finite extension in characteristic zero](../../../FieldTheory/transcendental-extensions/differential-fields-and-logarithmic-derivatives/finite-extension.md): extend the derivation in the trace-reduction step.
- [Logarithmic derivatives turn products into sums](../../../FieldTheory/transcendental-extensions/differential-fields-and-logarithmic-derivatives/products.md): express the logarithmic derivative of a norm product as a sum.
- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Sources

- M. Rosenlicht, "Liouville's theorem on functions with elementary integrals," *Pacific J. Math.* 24 (1968), 153–161 (Theorem, p. 155), <https://doi.org/10.2140/pjm.1968.24.153>.
- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 5 (§5.5, Theorem 5.5.3), <https://doi.org/10.1007/b138171>.
