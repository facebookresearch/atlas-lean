# Extending a ring map to skew fractions

Let $K$ be a field and $\sigma$ an automorphism of finite order $r$ with fixed field $F$. Write $Y=X^r$, $A=K[X^{\pm1};\sigma]$ with $Xa=\sigma(a)X$ for $a\in K$, and $Z=F[Y,Y^{-1}]$. Put $Q=\operatorname{Frac}(Z)\otimes_Z A$ and $\iota(f)=1\otimes f$ for $f\in A$.

Let $T$ be any unital ring, not necessarily commutative. Suppose that $\varphi:A\to T$ is a unital ring homomorphism and that $\varphi(a)$ is a unit of $T$ for **every** nonzero $a\in A$.

There is exactly one unital ring homomorphism $\psi:Q\to T$ with $\psi\circ\iota=\varphi$. It is given, independently of the presentation, by

$$
\psi(D^{-1}\otimes f)=\varphi(D)^{-1}\varphi(f)
\qquad (0\ne D\in Z,\ f\in A).
$$

On the right, $\varphi(D)^{-1}$ denotes the two-sided inverse in $T$.

## Depends on

- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)
- [Extending a skew Laurent ring over its center](central-scalar-extension.md)
- [Ring with identity](../../../rings-and-fields/ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [A single central denominator for a Laurent tensor](single-laurent-fraction.md)
- [Localization of a module at a multiplicatively closed subset](../../../modules/module-localization.md)
- [Tensoring with a localized semiring localizes a semimodule](localizing-by-tensor-product.md)

## Sources

- Xavier Caruso, [*A theory of residues for skew rational functions*](https://jep.centre-mersenne.org/item/10.5802/jep.169.pdf), *Journal de l’École polytechnique — Mathématiques* **8** (2021), 1159–1192, §1, p. 1161, for the rings; §1.2, diagram (5), p. 1162, and the proof of Theorem 1.2.1, equation (6) and the paragraph following it, p. 1163.
