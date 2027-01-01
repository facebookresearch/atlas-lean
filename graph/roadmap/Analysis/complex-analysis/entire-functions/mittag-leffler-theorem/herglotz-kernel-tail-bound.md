# Tail bound for the Herglotz kernel $1/(s-z)-s/(1+s^2)$ when $|z|\le R$ and $|s|\ge2R+1$

For $s\in\mathbb R$ and $z\in\mathbb C$ with $z\neq s$ write

$$
\varphi_s(z)=\frac1{s-z}-\frac{s}{1+s^2}.
$$

**Lemma.** Let $R\ge0$, let $s\in\mathbb R$ with $|s|\ge2R+1$, and let $z\in\mathbb C$ with $|z|\le R$. Then $z\neq s$ and

$$
|\varphi_s(z)|\le\frac{2(1+R)}{1+s^2}\qquad\text{and}\qquad\frac1{|s-z|^2}\le\frac4{1+s^2}.
$$

## Depends on

- Only the complex numbers with their absolute value are used.

## Proof depends on

- [The axioms of an absolute value](../../../normed-groups-and-fields/absolute-values-on-a-semiring/the-axioms-of-an-absolute-value.md): multiplicativity and the triangle inequality for the absolute value of $\mathbb C$, applied to the identity $\varphi_s(z)=\dfrac{1+sz}{(s-z)(1+s^2)}$ and to the lower bound $|s-z|\ge|s|-R\ge(|s|+1)/2$.

## Expansion

- Formalize the bound.

## Sources

- Derived here.
