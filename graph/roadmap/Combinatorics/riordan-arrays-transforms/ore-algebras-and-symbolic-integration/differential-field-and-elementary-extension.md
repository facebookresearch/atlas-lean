# Differential field and elementary differential extension

A differential field $(F, D)$ is a field equipped with a derivation $D$, and an elementary differential extension adjoins a finite tower of algebraic, logarithmic ($D\theta = Du/u$), and exponential ($D\theta / \theta = Du$) elements.

Let $F$ be a field of characteristic $0$. A **derivation** on $F$ is an additive map $D : F \to F$ satisfying the Leibniz rule $D(a b) = D(a)\, b + a\, D(b)$ for all $a, b \in F$, and the pair $(F, D)$ is a **differential field**. Its **field of constants** is

$$
C_F = \ker(D) = \{c \in F : D(c) = 0\},
$$

which is a subfield of $F$ containing $\mathbb{Q}$.

A differential field extension $(E, D) \supseteq (F, D)$ (meaning $E \supseteq F$ and $D|_F$ agrees with the derivation on $F$) is an **elementary extension** of $(F, D)$ if there exists a finite chain of intermediate differential fields $F = F_0 \subseteq F_1 \subseteq \cdots \subseteq F_m = E$ such that for each $1 \le i \le m$, $F_i = F_{i - 1}(\theta_i)$ where $\theta_i$ satisfies one of the three elementary-generator conditions:

1. **Algebraic:** $\theta_i$ is algebraic over $F_{i - 1}$;
2. **Logarithmic:** there exists $u_i \in F_{i - 1}^\times$ such that $D(\theta_i) = D(u_i) / u_i$ (written $\theta_i = \log u_i$);
3. **Exponential:** there exists $u_i \in F_{i - 1}$ such that $\theta_i \neq 0$ and $D(\theta_i) = \theta_i\, D(u_i)$ (written $\theta_i = \exp u_i$).

An element $f \in F$ has an **elementary antiderivative** over $(F, D)$ if there exists an elementary extension $(E, D) \supseteq (F, D)$ with $C_E = C_F$ and an element $g \in E$ such that $D(g) = f$.

## Depends on

- [The algebraic logarithmic derivative](../../../FieldTheory/transcendental-extensions/differential-fields-and-logarithmic-derivatives/logarithmic-derivative.md)
None.

## Proof depends on

None.

## Sources

- M. Rosenlicht, "Liouville's theorem on functions with elementary integrals," *Pacific J. Math.* 24 (1968), 153–161 (§1), <https://doi.org/10.2140/pjm.1968.24.153>.
- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 3 (§3.1) and Chapter 5 (§5.1, Definition 5.1.2), <https://doi.org/10.1007/b138171>.
