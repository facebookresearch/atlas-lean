# The several-variable sine sign dichotomy without pi

**Theorem (Laczkovich, as stated by Poonen in §9.1.3).** There are a positive integer $n$ and a fixed polynomial $P \in \mathbb Z[t,x_1,\ldots,x_n,y_1,\ldots,y_n]$ with the following property. For each integer $a$, define $G_a : \mathbb R^n \to \mathbb R$ by

$$
G_a(x_1,\ldots,x_n)=P(a,x_1,\ldots,x_n,\sin x_1,\ldots,\sin x_n).
$$

Either $G_a$ is greater than $1$ at every point, or it takes a value less than $-1$ at one point and a value greater than $1$ at another. No algorithm can determine which case holds from $a$.

The change from [Everywhere positivity of polynomials in the variables and their sines is undecidable](sign-of-polynomials-in-variables-and-sines.md) is that the sine arguments are $x_i$, not $\pi x_i$.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- B. Poonen, “Undecidable problems: a sampler”, in *Interpreting Gödel: Critical Essays* (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, <https://doi.org/10.1017/CBO9780511756306.015>; read as [arXiv:1204.0299v2](https://arxiv.org/abs/1204.0299v2), §9.1.3, Theorem 9.2 for the scaled statement and p. 15, the paragraph immediately before Theorem 9.4, for Laczkovich’s variant.
