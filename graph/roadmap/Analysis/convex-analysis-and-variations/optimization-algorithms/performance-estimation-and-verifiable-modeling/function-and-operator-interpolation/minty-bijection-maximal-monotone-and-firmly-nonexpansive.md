# Minty bijection between maximally monotone and firmly nonexpansive operators

On a real Hilbert space $H$, the resolvent map $A \mapsto J_A = (I + A)^{-1}$ is a bijection between maximally monotone operators on $H$ and firmly nonexpansive operators with full domain $H$, and the Cayley map $A \mapsto R_A = 2J_A - I$ is a bijection with full-domain nonexpansive operators.

Let $H$ be a real Hilbert space.

1. If $A \colon H \rightrightarrows H$ is maximally monotone, then $J_A = (I + A)^{-1} \colon H \to H$ is firmly nonexpansive with full domain $H$, and $R_A = 2 J_A - I \colon H \to H$ is nonexpansive with full domain $H$.
2. Conversely, if $T \colon H \to H$ is firmly nonexpansive on $H$, then $A := T^{-1} - I$ (meaning $\operatorname{gra} A = \{(Tz, z - Tz) : z \in H\}$) is maximally monotone on $H$ and satisfies $J_A = T$.
3. Equivalently, if $R \colon H \to H$ is nonexpansive on $H$, then $T := \frac{1}{2}(I + R)$ is firmly nonexpansive on $H$ and $A := T^{-1} - I$ is the unique maximally monotone operator with $R_A = R$.

Proof: for $(x_1, u_1), (x_2, u_2) \in \operatorname{gra} A$ with $z_k = x_k + u_k$, expanding $\|z_1 - z_2\|^2$ and $\langle x_1 - x_2, z_1 - z_2 \rangle$ gives

$$
\langle x_1 - x_2, z_1 - z_2 \rangle - \|x_1 - x_2\|^2 = \langle x_1 - x_2, u_1 - u_2 \rangle,
$$

and

$$
\|z_1 - z_2\|^2 - \|(x_1 - u_1) - (x_2 - u_2)\|^2 = 4\langle x_1 - x_2, u_1 - u_2 \rangle.
$$

Hence monotonicity of $A$ is algebraically identical to firm nonexpansiveness of $J_A$ and nonexpansiveness of $R_A$, while maximality of $A$ corresponds to $\operatorname{dom}(J_A) = \operatorname{ran}(I + A) = H$ by Minty's surjectivity theorem.

## Depends on

- [Resolvent and Cayley operator of a maximally monotone operator](resolvent-and-cayley-operator.md)
- [Firmly nonexpansive operators](firmly-nonexpansive-and-averaged-operators/firmly-nonexpansive-operators.md)
- [Minty's surjectivity theorem](minty-surjectivity-theorem.md)

## Proof depends on

- [Minty's surjectivity theorem](minty-surjectivity-theorem.md)
- [Resolvent and Cayley operator of a maximally monotone operator](resolvent-and-cayley-operator.md)
- [Firmly nonexpansive operators](firmly-nonexpansive-and-averaged-operators/firmly-nonexpansive-operators.md)
- [Firm nonexpansiveness through the reflected operator](firmly-nonexpansive-and-averaged-operators/firm-nonexpansiveness-through-the-reflected-operator.md)

## Sources

- G. J. Minty, "Monotone (nonlinear) operators in Hilbert space," *Duke Mathematical Journal* 29(3):341–346, 1962, [doi:10.1215/S0012-7094-62-02933-2](https://doi.org/10.1215/S0012-7094-62-02933-2).
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Proposition 23.8 and Theorem 23.10, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
