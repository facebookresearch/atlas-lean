# Inverting a skew Laurent fraction by a central multiple

Let $K$ be a field, $\sigma$ an automorphism of finite order $r$, $F$ its fixed field and $Y=X^r$. Let $A=K[X^{\pm1};\sigma]$ with $Xa=\sigma(a)X$ for $a\in K$, and put $Z=F[Y,Y^{-1}]$.

The ring $Q=\operatorname{Frac}(Z)\otimes_Z A$ is a division ring: it is nonzero and every nonzero element has a two-sided inverse. More precisely, take $0\ne D\in Z$ and $0\ne f\in A$. For any $g\in A$ and $0\ne N\in Z$ satisfying $fg=gf=N$, the inverse in $Q$ is

$$
(D^{-1}\otimes f)^{-1}=N^{-1}\otimes (gD).
$$

Here $D^{-1}$ and $N^{-1}$ are taken in $\operatorname{Frac}(Z)$, whereas $gD$ is a product in $A$.

## Depends on

- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)
- [Extending a skew Laurent ring over its center](central-scalar-extension.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [A single central denominator for a Laurent tensor](single-laurent-fraction.md)
- [A skew Laurent polynomial has a common central multiple on both sides](two-sided-central-multiple.md)

## Sources

- Xavier Caruso, [*A theory of residues for skew rational functions*](https://jep.centre-mersenne.org/item/10.5802/jep.169.pdf), *Journal de l’École polytechnique — Mathématiques* **8** (2021), 1159–1192, §1, p. 1161, for the rings; §1.2, Lemma 1.2.2 and its proof, and the inverse in the first paragraph of the proof of Theorem 1.2.1, p. 1163.
